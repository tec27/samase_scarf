use bumpalo::collections::Vec as BumpVec;

use scarf::analysis::{self, Control, FuncAnalysis};
use scarf::exec_state::{ExecutionState, VirtualAddress};
use scarf::{
    BinaryFile, BinarySection, DestOperand, DisasmError, MemAccess, MemAccessSize, Operand,
    OperandCtx, Operation, Rva, ArithOpType,
};

use crate::analysis::{AnalysisCtx, ArgCache, Patch};
use crate::analysis_find::{EntryOf, EntryOfResult, FunctionFinder, entry_of_until};
use crate::analysis_state::{
    AnalysisState, StateEnum, MiscClientSideAnalyzerState, HandleTargetedClickState,
};
use crate::call_tracker::CallTracker;
use crate::hash_map::HashMap;
use crate::struct_layouts;
use crate::util::{
    ControlExt, MemAccessExt, OperandExt, OptionExt, single_result_assign, if_arithmetic_eq_neq,
    is_global, bumpvec_with_capacity, ExecStateExt, make_jump_unconditional,
};
use crate::vtables::Vtables;

pub enum ResultOrEntries<'acx, T, Va: VirtualAddress> {
    Result(T),
    /// "not ok", but have entries of the functions for further analysis.
    Entries(BumpVec<'acx, Va>),
}

#[derive(Default)]
pub struct GameCoordConversion<'e> {
    pub screen_x: Option<Operand<'e>>,
    pub screen_y: Option<Operand<'e>>,
    pub scale: Option<Operand<'e>>,
}

#[derive(Clone, Debug)]
pub struct GameScreenRClick<'e, Va: VirtualAddress> {
    pub game_screen_rclick: Option<Va>,
    pub client_selection: Option<Operand<'e>>,
}

#[derive(Default)]
pub struct MiscClientSide<'e> {
    pub is_paused: Option<Operand<'e>>,
    pub is_targeting: Option<Operand<'e>>,
    pub is_placing_building: Option<Operand<'e>>,
}

pub struct StartTargeting<'e, Va: VirtualAddress> {
    pub start_targeting: Option<Va>,
    pub targeted_order_unit: Option<Operand<'e>>,
    pub targeted_order_ground: Option<Operand<'e>>,
    pub targeted_order_fow: Option<Operand<'e>>,
    pub minimap_cursor_type: Option<Operand<'e>>,
}

pub(crate) struct TargetingLclick<Va: VirtualAddress> {
    pub find_unit_for_click: Option<Va>,
    pub find_fow_sprite_for_click: Option<Va>,
    pub handle_targeted_click: Option<Va>,
}

pub(crate) struct HandleTargetedClick<Va: VirtualAddress> {
    pub check_weapon_targeting_flags: Option<Va>,
    pub check_tech_targeting: Option<Va>,
    pub check_order_targeting: Option<Va>,
    pub check_fow_order_targeting: Option<Va>,
}

pub(crate) struct CenterViewAction<'e, Va: VirtualAddress> {
    pub move_screen: Option<Va>,
    pub trigger_current_player: Option<Operand<'e>>,
    pub game_screen_width_bwpx: Option<Operand<'e>>,
    pub game_screen_height_bwpx: Option<Operand<'e>>,
}

pub(crate) struct InitIngameUi<'e, Va: VirtualAddress> {
    pub init_ingame_ui: Option<Va>,
    pub init_obs_ui: Option<Va>,
    pub load_consoles: Option<Va>,
    pub init_consoles: Option<Va>,
    pub get_ui_consoles: Option<Va>,
    pub ui_consoles: Option<Operand<'e>>,
    pub observer_ui: Option<Operand<'e>>,
}

pub(crate) struct GameScreenLClick<'e, Va: VirtualAddress> {
    pub stop_targeting: Option<Va>,
    pub place_building: Option<Va>,
    pub select_mouse_up: Option<Va>,
    pub select_mouse_move: Option<Va>,
    pub clip_cursor: Option<Va>,
    pub game_screen_rect_winpx: Option<Operand<'e>>,
    pub on_clip_cursor_end: Option<Operand<'e>>,
    pub select_start_x: Option<Operand<'e>>,
    pub select_start_y: Option<Operand<'e>>,
    pub is_selecting: Option<Operand<'e>>,
}

pub(crate) struct SelectMouseUp<Va: VirtualAddress> {
    pub decide_cursor_type: Option<Va>,
    pub set_current_cursor_type: Option<Va>,
    pub select_units: Option<Va>,
}

pub(crate) struct UpdateGameScreenSize<'e> {
    pub update_mode: Option<Operand<'e>>,
    pub game_screen_height_ratio: Option<Operand<'e>>,
}

pub(crate) struct TalkingPortrait<Va: VirtualAddress> {
    pub trigger_talking_portrait: Option<Va>,
    pub show_portrait: Option<Va>,
}

pub(crate) struct ShowPortrait<'e> {
    pub videos: Option<Operand<'e>>,
    pub talking_active: Option<Operand<'e>>,
    pub video_id: Option<Operand<'e>>,
}

pub(crate) struct LoadAllCursors<Va: VirtualAddress> {
    pub load_all_cursors: Option<Va>,
    pub load_ddsgrp_cursor: Option<Va>,
}

// Candidates are either a global ref with Some(global), or a call with None
fn game_screen_rclick_inner<'acx, 'e, E: ExecutionState<'e>>(
    analysis: &'acx AnalysisCtx<'e, E>,
    functions: &FunctionFinder<'_, 'e, E>,
    candidates: &[(E::VirtualAddress, Option<E::VirtualAddress>)],
    checked_functions: &mut BumpVec<'acx, E::VirtualAddress>,
) -> ResultOrEntries<'acx, (E::VirtualAddress, Operand<'e>), E::VirtualAddress> {
    let binary = analysis.binary;
    let ctx = analysis.ctx;
    let bump = &analysis.bump;
    let funcs = functions.functions();

    let mut result: Option<(E::VirtualAddress, Operand<'e>)> = None;
    let mut entries = BumpVec::new_in(bump);
    'outer: for &(middle_of_func, global_addr) in candidates {
        let res = entry_of_until(binary, &funcs, middle_of_func, |entry| {
            if checked_functions.contains(&entry) {
                return EntryOf::Stop;
            }
            checked_functions.push(entry);
            let mut analyzer = GameScreenRClickAnalyzer::<E> {
                call_found: false,
                result: None,
                mov_u32_max_seen: false,
                first_branch: true,
                middle_of_func,
                global_addr,
            };
            let mut analysis = FuncAnalysis::new(binary, ctx, entry);
            analysis.analyze(&mut analyzer);
            if let Some(res) = analyzer.result {
                return EntryOf::Ok(res);
            }
            if analyzer.call_found {
                EntryOf::Stop
            } else {
                EntryOf::Retry
            }
        });
        match res {
            EntryOfResult::Ok(show_rclick_error_if_needed, client_selection) => {
                entries.push(show_rclick_error_if_needed);
                let callers = functions.find_callers(analysis, show_rclick_error_if_needed);
                for f in callers {
                    let res: EntryOfResult<(), E::VirtualAddress> = entry_of_until(
                        binary,
                        &funcs,
                        f,
                        |entry| {
                            let mut analyzer = WasInstructionRan::<E> {
                                ins: f,
                                result: false,
                            };
                            let mut analysis = FuncAnalysis::new(binary, ctx, entry);
                            analysis.analyze(&mut analyzer);
                            if analyzer.result {
                                EntryOf::Stop
                            } else {
                                EntryOf::Retry
                            }
                        }
                    );
                    if let EntryOfResult::Entry(e) = res {
                        let res = Some((e, client_selection.clone()));
                        if single_result_assign(res, &mut result) {
                            break 'outer;
                        }
                    }
                }
            }
            EntryOfResult::Entry(e) => {
                entries.push(e);
            }
            EntryOfResult::None => (),
        }
    }
    match result {
        Some(s) => ResultOrEntries::Result(s),
        None => ResultOrEntries::Entries(entries),
    }
}

struct WasInstructionRan<'e, E: ExecutionState<'e>> {
    ins: E::VirtualAddress,
    result: bool,
}

impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for WasInstructionRan<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, _op: &Operation<'e>) {
        if ctrl.address() == self.ins {
            self.result = true;
            ctrl.end_analysis();
        }
    }
}

struct GameScreenRClickAnalyzer<'e, E: ExecutionState<'e>> {
    call_found: bool,
    first_branch: bool,
    mov_u32_max_seen: bool,
    result: Option<Operand<'e>>,
    middle_of_func: E::VirtualAddress,
    global_addr: Option<E::VirtualAddress>,
}

impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for GameScreenRClickAnalyzer<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let address = ctrl.address();
        if !self.call_found {
            let in_possible_range =
                address.as_u64() >= self.middle_of_func.as_u64() - 8 &&
                address <= self.middle_of_func;
            if in_possible_range {
                if let Some(global_addr) = self.global_addr {
                    if let Operation::Move(_, ref val) = *op {
                        // No need to resolve here, as the constant
                        // was found by just binary scanning,
                        self.call_found = val.if_memory()
                            .map(|x| x.address().1)
                            .or_else(|| val.if_constant())
                            .map(|x| x == global_addr.as_u64())
                            .is_some();
                    }
                } else {
                    self.call_found = address == self.middle_of_func;
                }
            }
        }
        if self.call_found && !self.first_branch {
            ctrl.end_analysis();
            return;
        }
        match *op {
            Operation::Move(ref dest, val) => {
                if !self.mov_u32_max_seen && self.first_branch {
                    let val = ctrl.resolve(val);
                    if val.if_constant().map(|x| x as u32) == Some(u32::MAX) {
                        if E::VirtualAddress::SIZE == 4 {
                            if let DestOperand::Memory(dest) = dest {
                                // Don't accept push -1 which is part of SEH scope in function
                                // prologue.
                                let ctx = ctrl.ctx();
                                if dest.address() == (ctx.register(4), 0) {
                                    let dest = ctrl.resolve_mem(dest);
                                    if dest.address() == (ctx.register(4), -8i64 as u64) {
                                        return;
                                    }
                                }
                            }
                        }
                        self.mov_u32_max_seen = true;
                    }
                }
            }
            Operation::Jump { condition, .. } => {
                if self.mov_u32_max_seen {
                    let condition = ctrl.resolve(condition);
                    let ctx = ctrl.ctx();
                    let client_selection = condition.if_arithmetic_eq()
                        .filter(|x| x.1 == ctx.const_0())
                        .and_then(|x| x.0.if_memory())
                        .map(|mem| {
                            ctx.mem_sub_const_op(mem, u64::from(11 * E::VirtualAddress::SIZE))
                        });
                    if let Some(csl) = client_selection {
                        self.result = Some(csl);
                    }
                }
                self.first_branch = false;
            }
            Operation::Call(..) => {
                self.first_branch = false;
            }
            _ => (),
        }
    }
}

// Candidates are either a global ref with Some(global), or a call with None
pub(crate) fn is_outside_game_screen<'a, E: ExecutionState<'a>>(
    analysis: &AnalysisCtx<'a, E>,
    game_screen_rclick: E::VirtualAddress,
) -> Option<E::VirtualAddress> {
    struct Analyzer<'a, E: ExecutionState<'a>> {
        result: Option<E::VirtualAddress>,
    }

    impl<'a, E: ExecutionState<'a>> scarf::Analyzer<'a> for Analyzer<'a, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'a, '_, '_, Self>, op: &Operation<'a>) {
            match *op {
                Operation::Jump { .. } => {
                    ctrl.end_analysis();
                }
                Operation::Call(to) => {
                    let to = ctrl.resolve_va(to);
                    let arg1 = ctrl.resolve_arg(0).unwrap_sext();
                    let arg2 = ctrl.resolve_arg(1).unwrap_sext();
                    if let Some(dest) = to {
                        if arg1.if_mem16().is_some() && arg2.if_mem16().is_some() {
                            self.result = Some(dest);
                            ctrl.end_analysis();
                        }
                    }
                }
                _ => (),
            }
        }
    }

    let binary = analysis.binary;
    let ctx = analysis.ctx;
    let mut analyzer = Analyzer::<E> {
        result: None,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, game_screen_rclick);
    analysis.analyze(&mut analyzer);
    analyzer.result
}

fn if_float_to_int<'e>(operand: Operand<'e>) -> Option<Operand<'e>> {
    match *operand.ty() {
        scarf::operand::OperandType::ArithmeticFloat(ref arith, _)
            if arith.ty == scarf::operand::ArithOpType::ToInt => Some(arith.left),
        _ => None,
    }
}

fn if_int_to_float<'e>(operand: Operand<'e>) -> Option<Operand<'e>> {
    match *operand.ty() {
        scarf::operand::OperandType::Arithmetic(ref arith)
            if arith.ty == scarf::operand::ArithOpType::ToFloat => Some(arith.left),
        _ => None,
    }
}

fn if_f32_div<'e>(operand: Operand<'e>) -> Option<(Operand<'e>, Operand<'e>)> {
    match *operand.ty() {
        scarf::operand::OperandType::ArithmeticFloat(ref arith, MemAccessSize::Mem32)
            if arith.ty == scarf::operand::ArithOpType::Div => Some((arith.left, arith.right)),
        _ => None,
    }
}

pub(crate) fn game_coord_conversion<'a, E: ExecutionState<'a>>(
    analysis: &AnalysisCtx<'a, E>,
    game_screen_rclick: E::VirtualAddress,
    is_outside_game_screen: E::VirtualAddress,
) -> GameCoordConversion<'a> {
    let mut result = GameCoordConversion::default();

    // Search for the collowing start in game_screen_rclick:
    // if is_outside_game_screen(event.x, event.y) == 0 {
    //     convert_screen_to_game(event, &mut out_xy);
    //     ...
    // } else {
    //     ...
    // }

    struct Analyzer<'a, 'b, E: ExecutionState<'a>> {
        depth: u32,
        result: &'b mut GameCoordConversion<'a>,
        set_eax_to_zero: bool,
        is_outside_game_screen: E::VirtualAddress,
        is_outside_game_screen_seen: bool,
        ctx: OperandCtx<'a>,
        args: &'b ArgCache<'a, E>,
    }

    impl<'a, 'b, E: ExecutionState<'a>> Analyzer<'a, 'b, E> {
        fn is_event_pos_in_game_coords_call<A: scarf::Analyzer<'a>>(
            &self,
            ctrl: &mut Control<'a, '_, '_, A>,
        ) -> bool {
            let arg2 = ctrl.resolve_arg(1);
            arg2 == self.args.on_entry(0)
        }

        // Check for screen_x + mem16[&event.x] / scale
        fn check_move<'e>(val: Operand<'e>) -> Option<(Operand<'e>, Operand<'e>, u32)> {
            val.if_arithmetic_add()
                .and_either(|x| x.if_mem32().map(|_| x))
                .and_then(|(screen_coord, other)| {
                    if_float_to_int(other)
                        .and_then(if_f32_div)
                        .and_then(|(l, divisor)| {
                            if_int_to_float(l)
                                .and_then(|x| x.unwrap_sext().if_mem16())
                                .map(|mem| (screen_coord, divisor, mem.address().1 as u32))
                        })
                })
        }
    }

    impl<'a, 'b, E: ExecutionState<'a>> scarf::Analyzer<'a> for Analyzer<'a, 'b, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'a, '_, '_, Self>, op: &Operation<'a>) {
            if self.set_eax_to_zero {
                self.set_eax_to_zero = false;
                ctrl.set_register(0, self.ctx.const_0());
                return;
            }
            match *op {
                Operation::Call(to) => {
                    if let Some(dest) = ctrl.resolve_va(to) {
                        if !self.is_outside_game_screen_seen {
                            if dest == self.is_outside_game_screen {
                                self.is_outside_game_screen_seen = true;
                                self.set_eax_to_zero = true;
                            }
                            return;
                        }

                        if self.depth == 0 {
                            if self.is_event_pos_in_game_coords_call(ctrl) {
                                self.depth += 1;
                                ctrl.inline(self, dest);
                                ctrl.skip_operation();
                                self.depth -= 1;
                            }
                        } else if self.depth == 3 {
                            ctrl.end_analysis();
                            return;
                        } else {
                            self.depth += 1;
                            ctrl.inline(self, dest);
                            ctrl.skip_operation();
                            self.depth -= 1;
                        }
                        if self.result.screen_x.is_some() {
                            ctrl.end_analysis();
                        }
                    }
                }
                Operation::Move(_, val) => {
                    if self.depth != 0 {
                        let val = ctrl.resolve(val);
                        let result = Self::check_move(val);
                        if let Some((screen_coord, scale, struct_offset)) = result {
                            if struct_offset == E::struct_layouts().event_mouse_xy() as u32 {
                                self.result.screen_x = Some(screen_coord);
                                self.result.scale = Some(scale);
                            } else {
                                self.result.screen_y = Some(screen_coord);
                            }
                            if self.result.screen_x.is_some() && self.result.screen_y.is_some() {
                                ctrl.end_analysis();
                            }
                        }
                    }
                }
                _ => (),
            }
        }
    }

    let binary = analysis.binary;
    let ctx = analysis.ctx;
    let mut analyzer = Analyzer {
        result: &mut result,
        depth: 0,
        set_eax_to_zero: false,
        is_outside_game_screen_seen: false,
        is_outside_game_screen,
        ctx,
        args: &analysis.arg_cache,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, game_screen_rclick);
    analysis.analyze(&mut analyzer);

    result
}

pub(crate) fn game_screen_rclick<'e, E: ExecutionState<'e>>(
    analysis: &AnalysisCtx<'e, E>,
    units_dat: (E::VirtualAddress, u32),
    functions: &FunctionFinder<'_, 'e, E>,
) -> GameScreenRClick<'e, E::VirtualAddress> {
    let binary = analysis.binary;
    let bump = &analysis.bump;

    // units_dat_rlick_order is accessed by get_rclick_order,
    // which is called/inlined by show_rclick_error_if_needed,
    // which is recognized from moving -1 into a local at start of the function,
    // which also contains loop over client selection (while ptr != &client_selection[0])
    // game_screen_rclick should be only caller of show_rclick_error_if_needed

    let rclick_order = binary.read_address(units_dat.0 + 0x1c * units_dat.1)
        .unwrap_or_else(|_| E::VirtualAddress::from_u64(0));
    let uses = BumpVec::from_iter_in(
        functions.find_functions_using_global(analysis, rclick_order)
            .into_iter()
            .map(|x| (x.use_address, Some(rclick_order))),
        bump,
    );
    let mut checked_functions = bumpvec_with_capacity(0x20, bump);
    let result = game_screen_rclick_inner(analysis, functions, &uses, &mut checked_functions);
    let result = match result {
        ResultOrEntries::Entries(entries) => {
            let callers = entries.iter().flat_map(|&f| {
                functions.find_callers(analysis, f).into_iter().map(|x| (x, None))
            });
            let callers = BumpVec::from_iter_in(callers, bump);
            game_screen_rclick_inner(analysis, functions, &callers, &mut checked_functions)
        }
        ResultOrEntries::Result(o) => ResultOrEntries::Result(o),
    };

    match result {
        ResultOrEntries::Result((rclick, csl)) => GameScreenRClick {
            client_selection: Some(csl),
            game_screen_rclick: Some(rclick),
        },
        ResultOrEntries::Entries(..) => GameScreenRClick {
            client_selection: None,
            game_screen_rclick: None,
        },
    }
}

pub(crate) fn misc_clientside<'e, E: ExecutionState<'e>>(
    analysis: &AnalysisCtx<'e, E>,
    is_multiplayer: Operand<'e>,
    scmain_state: Operand<'e>,
    vtables: &Vtables<'e, E::VirtualAddress>,
    functions: &FunctionFinder<'_, 'e, E>,
) -> MiscClientSide<'e> {
    let mut result = MiscClientSide {
        is_paused: None,
        is_placing_building: None,
        is_targeting: None,
    };
    // Options menu popup does the usual pausing game/canceling placement/targeting
    // Get init func from its vtable, then search for a inner function
    // if this.vtable_fn() == 0 {
    //    ui_switching_to_dialog();
    // }
    //
    // ui_switching_to_dialog has the checks:
    // if is_multiplayer == 0 {
    //    pause_game()
    // }
    // if scmain_state == 3 {
    //   if is_placing_building {
    //     end_building_placement()
    //   }
    //   if is_targeting {
    //     end_targeting()
    //   }
    // }
    let bump = &analysis.bump;
    let vtables = vtables.vtables_starting_with(b".?AVOptionsMenuPopup@glues@@\0")
        .map(|x| x.address);
    let mut vtables = BumpVec::from_iter_in(vtables, bump);
    if vtables.is_empty() {
        vtables = options_menu_vtables_fallback(analysis, functions);
    }
    let binary = analysis.binary;
    let ctx = analysis.ctx;
    let vtable_fn_result_op = ctx.custom(0);
    for vtable in vtables {
        let init_func = match binary.read_address(vtable + 0x3 * E::VirtualAddress::SIZE) {
            Ok(o) => o,
            Err(_) => continue,
        };
        let state = MiscClientSideAnalyzerState::Begin;
        let state = AnalysisState::new(bump, StateEnum::MiscClientSide(state));
        let mut analyzer = MiscClientSideAnalyzer {
            result: &mut result,
            done: false,
            inline_depth: 0,
            vtable_fn_result_op,
            is_multiplayer,
            scmain_state,
            branch_start_states: Default::default(),
            binary,
            phantom: Default::default(),
        };
        let exec = E::initial_state(ctx, binary);
        let mut analysis = FuncAnalysis::custom_state(binary, ctx, init_func, exec, state);
        analysis.analyze(&mut analyzer);
        // Not taking half-complete results for this, I don't have the confidence
        // that they would be right.
        if analyzer.done {
            break;
        } else {
            result = MiscClientSide {
                is_paused: None,
                is_placing_building: None,
                is_targeting: None,
            };
        }
    }
    result
}

/// No-RTTI fallback, find vtable from OptionsMenuPopup constructor
fn options_menu_vtables_fallback<'acx, 'e, E: ExecutionState<'e>>(
    actx: &'acx AnalysisCtx<'e, E>,
    functions: &FunctionFinder<'_, 'e, E>,
) -> BumpVec<'acx, E::VirtualAddress> {
    let str_refs = crate::dialog::dialog_string_refs(
        actx,
        functions,
        b"rez\\gluoptionspopup",
        b"gluoptionspopup.ui",
    );
    let funcs = functions.functions();
    let bump = &actx.bump;
    let binary = actx.binary;
    let ctx = actx.ctx;
    let mut result = bumpvec_with_capacity(0x4, bump);
    for str_ref in &str_refs {
        entry_of_until(binary, &funcs, str_ref.use_address, |entry| {
            let mut analyzer = FindConstructorVtable::<E> {
                use_address: str_ref.use_address,
                result: &mut result,
                entry_of: EntryOf::Retry,
                rdata: actx.binary_sections.rdata,
            };

            let mut analysis = FuncAnalysis::new(binary, ctx, entry);
            analysis.analyze(&mut analyzer);
            analyzer.entry_of
        });
        if !result.is_empty() {
            break;
        }
    }
    result
}

struct FindConstructorVtable<'a, 'acx, 'e, E: ExecutionState<'e>> {
    use_address: E::VirtualAddress,
    result: &'a mut BumpVec<'acx, E::VirtualAddress>,
    rdata: &'e BinarySection<E::VirtualAddress>,
    entry_of: EntryOf<()>,
}

impl<'a, 'acx, 'e: 'acx, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    FindConstructorVtable<'a, 'acx, 'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;

    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if self.use_address >= ctrl.address() &&
            self.use_address < ctrl.current_instruction_end()
        {
            self.entry_of = EntryOf::Ok(());
        }
        if let Operation::Move(DestOperand::Memory(ref mem), value) = *op {
            if mem.size == E::WORD_SIZE {
                let value = ctrl.resolve(value);
                if let Some(c) = value.if_constant() {
                    let addr = E::VirtualAddress::from_u64(c);
                    if self.rdata.contains(addr) {
                        let mem = ctrl.resolve_mem(mem);
                        let ctx = ctrl.ctx();
                        let (base, offset) = mem.address();
                        if base == ctx.register(1) {
                            // There are 2 vtables, one at offset 0 and other at higher
                            // The one at 0 is one needed here.
                            if offset == 0 {
                                self.result.push(addr);
                                ctrl.end_analysis();
                                self.entry_of = EntryOf::Ok(());
                            }
                        }
                    }
                }
            }
        }
    }
}

struct MiscClientSideAnalyzer<'a, 'acx, 'e, E: ExecutionState<'e>> {
    result: &'a mut MiscClientSide<'e>,
    done: bool,
    inline_depth: u8,
    vtable_fn_result_op: Operand<'e>,
    is_multiplayer: Operand<'e>,
    scmain_state: Operand<'e>,
    branch_start_states: HashMap<Rva, MiscClientSideAnalyzerState>,
    binary: &'a BinaryFile<E::VirtualAddress>,
    phantom: std::marker::PhantomData<&'acx ()>,
}

impl<'a, 'acx, 'e: 'acx, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    MiscClientSideAnalyzer<'a, 'acx, 'e, E>
{
    type State = AnalysisState<'acx, 'e>;
    type Exec = E;

    fn branch_start(&mut self, ctrl: &mut Control<'e, '_, '_, Self>) {
        let rva = Rva((ctrl.address().as_u64() - self.binary.base.as_u64()) as u32);
        if let Some(state) = self.branch_start_states.remove(&rva) {
            if state == MiscClientSideAnalyzerState::MultiplayerZeroBranch {
                self.inline_depth = 0;
            }
            ctrl.user_state().set(state);
        }
    }

    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        use MiscClientSideAnalyzerState as State;
        match ctrl.user_state().get::<State>() {
            State::End => {
                ctrl.end_branch();
            }
            State::Begin => self.state_begin(ctrl, op),
            State::OnVtableFnZeroBranch => self.state_vtable_fn_zero_branch(ctrl, op),
            State::MultiplayerZeroBranch => self.state_multiplayer_zero_branch(ctrl, op),
            State::ScMainStateThreeBranch | State::IsPlacingBuildingFound => {
                self.state_check_placing_building_or_targeting(ctrl, op);
            }
        }
    }
}

impl<'a, 'acx, 'e: 'acx, E: ExecutionState<'e>> MiscClientSideAnalyzer<'a, 'acx, 'e, E> {
    fn state_begin(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        use MiscClientSideAnalyzerState as State;
        // Check for the this.vtable_fn() call and
        let ctx = ctrl.ctx();
        match *op {
            Operation::Call(dest) => {
                let dest = ctrl.resolve(dest);
                // call [[ecx] + offset]
                let is_vtable_fn = ctrl.if_mem_word(dest)
                    .and_then(|x| ctrl.if_mem_word_offset(x.address().0, 0))
                    .filter(|&x| x == ctx.register(1))
                    .is_some();
                if is_vtable_fn {
                    ctrl.skip_operation();
                    ctrl.set_register(0, self.vtable_fn_result_op);
                }

            }
            Operation::Jump { condition, to } => {
                let cond = ctrl.resolve(condition);
                let cond_ok = if_arithmetic_eq_neq(cond)
                    .filter(|x| x.1 == ctx.const_0())
                    .filter(|x| Operand::and_masked(x.0).0 == self.vtable_fn_result_op)
                    .map(|x| x.2);
                if let Some(is_eq) = cond_ok {
                    // is_eq: true jumps if x == 0
                    // is_eq: false jumps if x != 0
                    let branch_start = match is_eq {
                        true => match ctrl.resolve_va(to) {
                            Some(s) => s,
                            None => return,
                        },
                        false => ctrl.current_instruction_end(),
                    };
                    let rva = Rva((branch_start.as_u64() - self.binary.base.as_u64()) as u32);
                    self.branch_start_states.insert(rva, State::OnVtableFnZeroBranch);
                }
            }
            _ => (),
        }
    }

    fn state_vtable_fn_zero_branch(
        &mut self,
        ctrl: &mut Control<'e, '_, '_, Self>,
        op: &Operation<'e>,
    ) {
        use MiscClientSideAnalyzerState as State;
        match *op {
            Operation::Call(dest) => {
                if self.inline_depth < 2 {
                    // Inline once fully to ui_switching_to_dialog,
                    // also allow partial inlining is is_multiplayer read
                    // is inside function
                    let old_inline_depth = self.inline_depth;
                    self.inline_depth += 1;
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        ctrl.inline(self, dest);
                        ctrl.skip_operation();
                    }
                    self.inline_depth = old_inline_depth;
                    if self.done {
                        ctrl.end_analysis();
                    }
                }
            }
            Operation::Jump { condition, to } => {
                if self.inline_depth == 2 {
                    ctrl.end_analysis();
                }
                let cond = ctrl.resolve(condition);
                let cond_ok = if_arithmetic_eq_neq(cond)
                    .and_then(|(l, r, is_eq)| {
                        Some((l, r))
                            .and_either_other(|x| x.if_constant().filter(|&c| c == 0))
                            .filter(|&x| x == self.is_multiplayer)?;
                        Some(is_eq)
                    });
                if let Some(is_eq) = cond_ok {
                    let branch_start = match is_eq {
                        true => match ctrl.resolve_va(to) {
                            Some(s) => s,
                            None => return,
                        },
                        false => ctrl.current_instruction_end(),
                    };
                    let rva = Rva((branch_start.as_u64() - self.binary.base.as_u64()) as u32);
                    self.branch_start_states.insert(rva, State::MultiplayerZeroBranch);
                }
            }
            _ => (),
        }
    }

    fn state_multiplayer_zero_branch(
        &mut self,
        ctrl: &mut Control<'e, '_, '_, Self>,
        op: &Operation<'e>,
    ) {
        use MiscClientSideAnalyzerState as State;
        match *op {
            Operation::Call(dest) => {
                if let Some(dest) = ctrl.resolve_va(dest) {
                    if self.inline_depth == 0 {
                        self.inline_depth += 1;
                        ctrl.inline(self, dest);
                        ctrl.skip_operation();
                        self.inline_depth -= 1;
                    }
                }
            }
            Operation::Jump { condition, to } => {
                let cond = ctrl.resolve(condition);
                // Check for if_paused if inlining,
                // otherwise for scmain_state == 3
                if self.inline_depth == 0 {
                    let cond_ok = if_arithmetic_eq_neq(cond)
                        .and_then(|(l, r, is_eq)| {
                            Some((l, r))
                                .and_either_other(|x| x.if_constant().filter(|&c| c == 3))
                                .map(|x| Operand::and_masked(x).0)
                                .filter(|&x| x == self.scmain_state)?;
                            Some(is_eq)
                        });
                    if let Some(is_eq) = cond_ok {
                        let branch_start = match is_eq {
                            true => match ctrl.resolve_va(to) {
                                Some(s) => s,
                                None => return,
                            },
                            false => ctrl.current_instruction_end(),
                        };
                        let rva = Rva((branch_start.as_u64() - self.binary.base.as_u64()) as u32);
                        self.branch_start_states.insert(rva, State::ScMainStateThreeBranch);
                    }
                } else {
                    if self.result.is_paused.is_none() {
                        let is_paused = if_arithmetic_eq_neq(cond)
                            .map(|(l, r, _)| (l, r))
                            .and_either_other(|x| x.if_constant().filter(|&c| c == 0));
                        if let Some(is_paused) = is_paused {
                            self.result.is_paused = Some(is_paused.clone());
                        }
                    }
                    ctrl.end_analysis();
                }
            }
            _ => (),
        }
    }

    fn state_check_placing_building_or_targeting(
        &mut self,
        ctrl: &mut Control<'e, '_, '_, Self>,
        op: &Operation<'e>,
    ) {
        use MiscClientSideAnalyzerState as State;
        // These two are similar checks.
        match *op {
            Operation::Call(dest) => {
                if let Some(dest) = ctrl.resolve_va(dest) {
                    if self.inline_depth == 0 {
                        self.inline_depth += 1;
                        ctrl.inline(self, dest);
                        ctrl.skip_operation();
                        self.inline_depth -= 1;
                    }
                }
            }
            Operation::Jump { condition, .. } => {
                let cond = ctrl.resolve(condition);
                if self.inline_depth == 0 {
                    let ctx = ctrl.ctx();
                    // Condition should always be x == 0,
                    // check for that to avoid confusing with `x != 0` assertion jump
                    let cond_ok = if_arithmetic_eq_neq(cond)
                        .filter(|x| x.1 == ctx.const_0() && x.2 == true)
                        .map(|x| x.0);
                    if let Some(op) = cond_ok {
                        let state = ctrl.user_state().get::<State>();
                        if *state == State::ScMainStateThreeBranch {
                            self.result.is_placing_building = Some(op.clone());
                            *state = State::IsPlacingBuildingFound;
                        } else {
                            self.result.is_targeting = Some(op.clone());
                            self.done = true;
                            *state = State::End;
                            ctrl.end_analysis();
                        }
                    }
                } else {
                    // Only inline functions which are jumpless (e.g. get_is_targeting)
                    ctrl.end_analysis();
                }
            }
            _ => (),
        }
    }
}

pub(crate) fn start_targeting<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    button_sets: E::VirtualAddress,
) -> StartTargeting<'e, E::VirtualAddress> {
    let mut result = StartTargeting {
        start_targeting: None,
        targeted_order_unit: None,
        targeted_order_ground: None,
        targeted_order_fow: None,
        minimap_cursor_type: None,
    };

    // Patrol button action (buttonsets[0][3].action) should just call
    // start_targeting(0x98, 0x98, 0x98)
    // start_targeting arg1 is unit target, arg 2 ground target, arg 3 fow target,
    // they get stored to targeted_order_x globals.
    // Additionally it writes 2 to minimap_cursor_type.

    let binary = actx.binary;
    let ctx = actx.ctx;
    let patrol_action =
        match struct_layouts::button_set_index_to_action(binary, button_sets, 0, 3)
    {
        Some(s) => s,
        None => return result,
    };
    let mut analyzer = StartTargetingAnalyzer {
        result: &mut result,
        arg_cache: &actx.arg_cache,
        in_start_targeting: false,
        results_found: 0,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, patrol_action);
    analysis.analyze(&mut analyzer);

    result
}

struct StartTargetingAnalyzer<'e, 'a, E: ExecutionState<'e>> {
    result: &'a mut StartTargeting<'e, E::VirtualAddress>,
    arg_cache: &'a ArgCache<'e, E>,
    in_start_targeting: bool,
    results_found: u8,
}

impl<'e, 'a, E: ExecutionState<'e>> scarf::Analyzer<'e> for StartTargetingAnalyzer<'e, 'a, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if !self.in_start_targeting {
            let ctx = ctrl.ctx();
            let dest = if let Operation::Call(dest) = *op {
                dest
            } else if let Operation::Jump { to, condition } = *op {
                // Tail call
                let esp = ctx.register(4);
                if condition == ctx.const_1() && ctrl.resolve(esp) == esp {
                    to
                } else {
                    return;
                }
            } else {
                return;
            };
            if let Some(dest) = ctrl.resolve_va(dest) {
                let ok = (0..3).all(|i| {
                    ctrl.resolve_arg_u8(i).if_constant() == Some(0x98)
                });
                if ok {
                    self.result.start_targeting = Some(dest);
                    self.in_start_targeting = true;
                    let binary = ctrl.binary();
                    let mut analysis = FuncAnalysis::new(binary, ctx, dest);
                    analysis.analyze(self);
                    ctrl.end_analysis();
                }
            }
        } else {
            if let Operation::Move(DestOperand::Memory(ref mem), value) = *op {
                let mem = ctrl.resolve_mem(mem);
                if mem.is_global() {
                    let ctx = ctrl.ctx();
                    let value = ctx.and_const(ctrl.resolve(value), 0xff);
                    let result = &mut self.result;
                    let result_out = if value.if_constant() == Some(2) {
                        &mut result.minimap_cursor_type
                    } else if value == ctx.and_const(self.arg_cache.on_entry(0), 0xff) {
                        &mut result.targeted_order_unit
                    } else if value == ctx.and_const(self.arg_cache.on_entry(1), 0xff) {
                        &mut result.targeted_order_ground
                    } else if value == ctx.and_const(self.arg_cache.on_entry(2), 0xff) {
                        &mut result.targeted_order_fow
                    } else {
                        return;
                    };
                    if single_result_assign(Some(ctx.memory(&mem)), result_out) {
                        if self.results_found >= 3 {
                            ctrl.end_analysis();
                            return;
                        }
                        self.results_found += 1;
                    }
                }
            }
        }
    }
}

pub(crate) fn analyze_targeting_lclick<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    lclick: E::VirtualAddress,
) -> TargetingLclick<E::VirtualAddress> {
    let mut result = TargetingLclick {
        find_unit_for_click: None,
        find_fow_sprite_for_click: None,
        handle_targeted_click: None,
    };

    // There should be the following calls
    // event_coords_to_game(&mut xy, arg1)
    // unit = find_unit_for_click(xy[0], xy[1])
    // fow = find_fow_sprite_for_click(xy[0], xy[1], unit)
    // handle_targeted_click(xy[0], xy[1], unit, fow ? fow : e4)

    let binary = actx.binary;
    let ctx = actx.ctx;
    let mut analyzer = TargetingLclickAnalyzer {
        result: &mut result,
        arg_cache: &actx.arg_cache,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, lclick);
    analysis.analyze(&mut analyzer);

    result
}

struct TargetingLclickAnalyzer<'e, 'a, E: ExecutionState<'e>> {
    result: &'a mut TargetingLclick<E::VirtualAddress>,
    arg_cache: &'a ArgCache<'e, E>,
}

impl<'e, 'a, E: ExecutionState<'e>> scarf::Analyzer<'e> for TargetingLclickAnalyzer<'e, 'a, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Call(dest) = *op {
            let ctx = ctrl.ctx();
            let arg1 = ctrl.resolve_arg(0);
            let arg2 = ctrl.resolve_arg(1);
            if arg2 == self.arg_cache.on_entry(0) {
                // event_coords_to_game, use Custom(0) for x and Custom(1) for y
                let mem = ctx.mem_access(arg1, 0, MemAccessSize::Mem32);
                ctrl.write_memory(&mem, ctx.custom(0));
                let mem = mem.with_offset_size(4, MemAccessSize::Mem32);
                ctrl.write_memory(&mem, ctx.custom(1));
            } else if Operand::and_masked(arg2).0.if_custom() == Some(1) &&
                Operand::and_masked(arg1).0.if_custom() == Some(0)
            {
                if let Some(dest) = ctrl.resolve_va(dest) {
                    let result = &mut self.result;
                    if result.find_unit_for_click.is_none() {
                        result.find_unit_for_click = Some(dest);
                        ctrl.do_call_with_result(ctx.custom(2));
                    } else {
                        let arg3 = ctrl.resolve_arg(2);
                        if arg3.if_custom() == Some(2) {
                            if result.find_fow_sprite_for_click.is_none() {
                                result.find_fow_sprite_for_click = Some(dest);
                            } else {
                                result.handle_targeted_click = Some(dest);
                                ctrl.end_analysis();
                            }
                        }
                    }
                }
            }
        }
    }
}

pub(crate) fn analyze_handle_targeted_click<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    handle_targeted_click: E::VirtualAddress,
    orders_dat: (E::VirtualAddress, u32),
) -> HandleTargetedClick<E::VirtualAddress> {
    let mut result = HandleTargetedClick {
        check_weapon_targeting_flags: None,
        check_tech_targeting: None,
        check_order_targeting: None,
        check_fow_order_targeting: None,
    };

    // Find check_weapon_targeting_flags(orders_dat_weapon[order], target(this arg3)),
    // preceded by orders_dat_use_weapon_targeting[order] != 0 jump
    //
    // Find check_tech_targeting(orders_dat_tech[order], target, fow, x, y, _),
    // preceded by orders_dat_tech[order] != 2c jump
    //
    // Find check_order_targeting(order, target, x, y, _)
    // and check_fow_order_targeting(order, fow, x, y, _)
    // in branch where weapon_targeting == false and tech == 2c
    //
    // `order` operand will be same Undefined for all checks, get it from one of the
    // orders_dat_x indexing jumps

    let binary = actx.binary;
    let ctx = actx.ctx;

    let orders_dat_use_weapon_targeting =
        match binary.read_address(orders_dat.0 + orders_dat.1 * 0x1)
    {
        Ok(o) => o,
        Err(_) => return result,
    };
    let orders_dat_weapon = match binary.read_address(orders_dat.0 + orders_dat.1 * 0xd) {
        Ok(o) => o,
        Err(_) => return result,
    };
    let orders_dat_tech = match binary.read_address(orders_dat.0 + orders_dat.1 * 0xe) {
        Ok(o) => o,
        Err(_) => return result,
    };

    let bump = &actx.bump;

    let mut analyzer = HandleTargetedClickAnalyzer {
        result: &mut result,
        arg_cache: &actx.arg_cache,
        orders_dat_use_weapon_targeting,
        orders_dat_tech,
        orders_dat_weapon,
        order_operand: None,
        phantom: Default::default(),
    };
    let state = HandleTargetedClickState {
        order_weapon_branch: None,
        order_tech_branch: None,
    };
    let state = AnalysisState::new(bump, StateEnum::HandleTargetedClick(state));
    let exec = E::initial_state(ctx, binary);
    let mut analysis =
        FuncAnalysis::custom_state(binary, ctx, handle_targeted_click, exec, state);
    analysis.analyze(&mut analyzer);

    result
}

struct HandleTargetedClickAnalyzer<'e, 'acx, 'a, E: ExecutionState<'e>> {
    result: &'a mut HandleTargetedClick<E::VirtualAddress>,
    arg_cache: &'a ArgCache<'e, E>,
    orders_dat_use_weapon_targeting: E::VirtualAddress,
    orders_dat_tech: E::VirtualAddress,
    orders_dat_weapon: E::VirtualAddress,
    order_operand: Option<Operand<'e>>,
    phantom: std::marker::PhantomData<&'acx ()>,
}

impl<'e: 'acx, 'acx, 'a, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    HandleTargetedClickAnalyzer<'e, 'acx, 'a, E>
{
    type State = AnalysisState<'acx, 'e>;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Jump { condition, to } = *op {
            if let Some(to) = ctrl.resolve_va(to) {
                let condition = ctrl.resolve(condition);
                let ok = if_arithmetic_eq_neq(condition)
                    .and_then(|(l, r, is_eq)| {
                        let constant = r.if_constant()?;
                        let mem = l.if_mem8()?;
                        let (index, address) = mem.address();
                        // false => order jump
                        let weapon_jump;
                        if address == self.orders_dat_use_weapon_targeting.as_u64() &&
                            constant == 0
                        {
                            weapon_jump = true;
                        } else if address == self.orders_dat_tech.as_u64() && constant == 0x2c {
                            weapon_jump = false;
                        } else {
                            return None;
                        }
                        if let Some(op) = self.order_operand {
                            if op != index {
                                return None;
                            }
                        } else {
                            self.order_operand = Some(index);
                        }
                        // For both cases eq branch is not weapon/tech branch:
                        // use_weapon_targeting == 0 or tech == NO_TECH
                        let no_jump = ctrl.current_instruction_end();
                        let (true_branch, false_branch) = match is_eq {
                            true => (no_jump, to),
                            false => (to, no_jump),
                        };
                        let state = ctrl.user_state().get::<HandleTargetedClickState>();
                        if weapon_jump {
                            state.order_weapon_branch = Some(true);
                        } else {
                            state.order_tech_branch = Some(true);
                        }
                        ctrl.add_branch_with_current_state(true_branch);
                        let state = ctrl.user_state().get::<HandleTargetedClickState>();
                        if weapon_jump {
                            state.order_weapon_branch = Some(false);
                        } else {
                            state.order_tech_branch = Some(false);
                        }
                        ctrl.continue_at_address(false_branch);
                        Some(())
                    })
                    .is_some();
                if !ok {
                    ctrl.assign_to_unresolved_on_eq_branch(condition, to);
                }
            }
        } else if let Operation::Call(dest) = *op {
            let dest = match ctrl.resolve_va(dest) {
                Some(s) => s,
                None => return,
            };
            let ctx = ctrl.ctx();
            let args: [Operand<'e>; 5] = array_init::array_init(|i| {
                ctrl.resolve_arg_thiscall(i as u8)
            });
            let state = ctrl.user_state().get::<HandleTargetedClickState>();
            let mut got_result = false;
            if state.order_weapon_branch == Some(true) {
                let ok =
                    self.is_dat_index(ctx.and_const(args[0], 0xff), self.orders_dat_weapon) &&
                    args[1] == self.arg_cache.on_entry(2);
                if ok {
                    single_result_assign(
                        Some(dest),
                        &mut self.result.check_weapon_targeting_flags,
                    );
                    got_result = true;
                }
            } else if state.order_tech_branch == Some(true) {
                let ok = self.is_dat_index(ctx.and_const(args[0], 0xff), self.orders_dat_tech) &&
                    args[1] == self.arg_cache.on_entry(2) &&
                    ctx.and_const(args[2], 0xffff) ==
                        ctx.and_const(self.arg_cache.on_entry(3), 0xffff) &&
                    ctx.and_const(args[3], 0xffff_ffff) ==
                        ctx.and_const(self.arg_cache.on_entry(0), 0xffff_ffff) &&
                    ctx.and_const(args[4], 0xffff_ffff) ==
                        ctx.and_const(self.arg_cache.on_entry(1), 0xffff_ffff);
                if ok {
                    single_result_assign(Some(dest), &mut self.result.check_tech_targeting);
                    got_result = true;
                }
            } else if state.order_weapon_branch == Some(false) &&
                state.order_tech_branch == Some(false)
            {
                let ok = Some(ctx.and_const(args[0], 0xff)) == self.order_operand &&
                    ctx.and_const(args[2], 0xffff_ffff) ==
                        ctx.and_const(self.arg_cache.on_entry(0), 0xffff_ffff) &&
                    ctx.and_const(args[3], 0xffff_ffff) ==
                        ctx.and_const(self.arg_cache.on_entry(1), 0xffff_ffff);
                if ok {
                    if args[1] == self.arg_cache.on_entry(2) {
                        single_result_assign(Some(dest), &mut self.result.check_order_targeting);
                        got_result = true;
                    } else if ctx.and_const(args[1], 0xffff) ==
                        ctx.and_const(self.arg_cache.on_entry(3), 0xffff)
                    {
                        single_result_assign(
                            Some(dest),
                            &mut self.result.check_fow_order_targeting,
                        );
                        got_result = true;
                    }
                }
            }
            if got_result {
                ctrl.end_branch();
                let result = &mut self.result;
                if result.check_weapon_targeting_flags.is_some() &&
                    result.check_tech_targeting.is_some() &&
                    result.check_order_targeting.is_some() &&
                    result.check_fow_order_targeting.is_some()
                {
                    ctrl.end_analysis();
                }
            }
        } else if let Operation::ConditionalMove(ref dest, val, condition) = *op {
            // Assume that orders_dat_obscured[x] is never 0xbd
            let condition = ctrl.resolve(condition);
            if let Some((_, right, is_eq)) = if_arithmetic_eq_neq(condition) {
                if right.if_constant() == Some(0xbd) {
                    // If move when x == bd => skip
                    // If move when x != bd => do unconditionally
                    ctrl.skip_operation();
                    if !is_eq {
                        ctrl.move_unresolved(dest, val);
                    }
                }
            }
        }
    }
}

impl<'e: 'acx, 'acx, 'a, E: ExecutionState<'e>> HandleTargetedClickAnalyzer<'e, 'acx, 'a, E> {
    fn is_dat_index(&mut self, op: Operand<'e>, dat: E::VirtualAddress) -> bool {
        op.if_mem8()
            .filter(|mem| {
                let (index, address) = mem.address();
                Some(index) == self.order_operand && address == dat.as_u64()
            })
            .is_some()
    }
}

pub(crate) fn analyze_center_view_action<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    trigger_actions: E::VirtualAddress,
    local_player_id: Operand<'e>,
    is_multiplayer: Operand<'e>,
) -> CenterViewAction<'e, E::VirtualAddress> {
    let mut result = CenterViewAction {
        move_screen: None,
        trigger_current_player: None,
        game_screen_width_bwpx: None,
        game_screen_height_bwpx: None,
    };

    let binary = actx.binary;
    let ctx = actx.ctx;
    let action_ptr = trigger_actions + E::VirtualAddress::SIZE * 0xa;
    let action = match binary.read_address(action_ptr) {
        Ok(o) => o,
        Err(_) => return result,
    };

    let mut analyzer = CenterViewActionAnalyzer {
        result: &mut result,
        local_player_id,
        call_tracker: CallTracker::with_capacity(actx, 0x1000_0000, 0x20),
    };
    let mut exec = E::initial_state(ctx, binary);
    // Center view has move-screen-over-time logic in single player,
    // this analysis just cares about instant move so set multiplayer = 1
    if let Some(mem) = is_multiplayer.if_memory() {
        exec.write_memory(mem, ctx.const_1());
    }
    let mut analysis = FuncAnalysis::custom_state(binary, ctx, action, exec, Default::default());
    analysis.analyze(&mut analyzer);

    result
}

struct CenterViewActionAnalyzer<'e, 'acx, 'a, E: ExecutionState<'e>> {
    result: &'a mut CenterViewAction<'e, E::VirtualAddress>,
    local_player_id: Operand<'e>,
    call_tracker: CallTracker<'acx, 'e, E>,
}

impl<'e: 'acx, 'acx, 'a, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    CenterViewActionAnalyzer<'e, 'acx, 'a, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if self.result.trigger_current_player.is_none() {
            // Search for jump trigger_current_player == local_player_id
            match *op {
                Operation::Jump { condition, .. } => {
                    let condition = ctrl.resolve(condition);
                    let result = condition.if_arithmetic_eq_neq()
                        .map(|x| (x.0, x.1))
                        .and_if_either_other(|x| x == self.local_player_id);
                    if let Some(result) = result {
                        self.result.trigger_current_player =
                            Some(self.call_tracker.resolve_calls(result));
                    }
                }
                Operation::Call(dest) => {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        self.call_tracker.add_call(ctrl, dest);
                    }
                }
                _ => (),
            }
        } else {
            if let Operation::Call(dest) = *op {
                if let Some(dest) = ctrl.resolve_va(dest) {
                    let arg1 = ctrl.resolve_arg(0);
                    let ctx = ctrl.ctx();
                    if let Some(w) = self.screen_size_from_move_screen_arg(ctx, arg1) {
                        let arg2 = ctrl.resolve_arg(1);
                        if let Some(h) = self.screen_size_from_move_screen_arg(ctx, arg2) {
                            self.result.move_screen = Some(dest);
                            self.result.game_screen_width_bwpx = Some(w);
                            self.result.game_screen_height_bwpx = Some(h);
                            ctrl.end_analysis();
                            return;
                        }
                    }
                    self.call_tracker.add_call_preserve_esp(ctrl, dest);
                }
            }
        }
    }
}

impl<'e: 'acx, 'acx, 'a, E: ExecutionState<'e>> CenterViewActionAnalyzer<'e, 'acx, 'a, E> {
    fn screen_size_from_move_screen_arg(
        &mut self,
        ctx: OperandCtx<'e>,
        value: Operand<'e>,
    ) -> Option<Operand<'e>> {
        // move_screen arguments are
        // int(loc.l + loc.r) / 2 - int(screen_w) / 2
        // Signed divisions are bit pain to inspect, so mask with 0x7fff_ffff
        let x = Operand::and_masked(value).0.if_arithmetic_sub()?.1;
        let x = Operand::and_masked(ctx.and_const(x, 0x7fff_ffff)).0
            .if_arithmetic_rsh_const(1)?;
        let (l, _) = x.if_arithmetic_sub()?;
        Some(self.call_tracker.resolve_calls(l))
    }
}

pub(crate) struct MoveScreen<'e, Va: VirtualAddress> {
    pub set_screen_position: Option<Va>,
    pub screen_scroll_max_x: Option<Operand<'e>>,
    pub screen_scroll_max_y: Option<Operand<'e>>,
}

pub(crate) fn analyze_move_screen<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    move_screen: E::VirtualAddress,
    screen_x: Operand<'e>,
    screen_y: Operand<'e>,
) -> MoveScreen<'e, E::VirtualAddress> {
    // move_screen(x, y) is
    //  if !is_smooth_screen_scroll_active() && !is_follow_player_view_active(0) {
    //      set_screen_position(x, y);
    //  }
    // with set_screen_position being a tail call on 32-bit.
    // set_screen_position clamps x to [0, screen_scroll_max_x] and y to
    // [0, screen_scroll_max_y], comparing the arguments against the limits, and stores
    // them to screen_x / screen_y.
    let mut result = MoveScreen {
        set_screen_position: None,
        screen_scroll_max_x: None,
        screen_scroll_max_y: None,
    };
    let binary = actx.binary;
    let ctx = actx.ctx;
    let mut analyzer = MoveScreenAnalyzer::<E> {
        candidates: bumpvec_with_capacity(0x8, &actx.bump),
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, move_screen);
    analysis.analyze(&mut analyzer);
    for (i, &func) in analyzer.candidates.iter().enumerate() {
        if func == move_screen || analyzer.candidates[..i].contains(&func) {
            continue;
        }
        if let Some((max_x, max_y)) = set_screen_position_limits(actx, func, screen_x, screen_y) {
            result.set_screen_position = Some(func);
            result.screen_scroll_max_x = Some(max_x);
            result.screen_scroll_max_y = Some(max_y);
            break;
        }
    }
    result
}

struct MoveScreenAnalyzer<'acx, 'e, E: ExecutionState<'e>> {
    /// Called functions and tail calls.
    candidates: BumpVec<'acx, E::VirtualAddress>,
}

impl<'acx, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for MoveScreenAnalyzer<'acx, 'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match *op {
            Operation::Call(dest) => {
                if let Some(dest) = ctrl.resolve_va(dest) {
                    self.candidates.push(dest);
                }
                // Keep esp known for the tail call check
                ctrl.skip_call_preserve_esp();
            }
            Operation::Jump { condition, to } => {
                let ctx = ctrl.ctx();
                if condition != ctx.const_1() {
                    return;
                }
                // Unconditional jump with the stack pointer back at its value on entry
                let esp = ctrl.resolve_register(4);
                if esp != ctx.register(4) {
                    return;
                }
                if let Some(to) = ctrl.resolve_va(to) {
                    self.candidates.push(to);
                    ctrl.end_branch();
                }
            }
            _ => (),
        }
    }
}

/// If `func` compares its first argument against a Mem32 global and second argument
/// against another, and writes to `screen_x` and `screen_y`, returns the two globals.
fn set_screen_position_limits<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    func: E::VirtualAddress,
    screen_x: Operand<'e>,
    screen_y: Operand<'e>,
) -> Option<(Operand<'e>, Operand<'e>)> {
    struct Analyzer<'e, E: ExecutionState<'e>> {
        args: [Operand<'e>; 2],
        limits: [Option<Operand<'e>>; 2],
        screen_pos: [Operand<'e>; 2],
        screen_pos_written: [bool; 2],
        phantom: std::marker::PhantomData<E>,
    }

    impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for Analyzer<'e, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
            match *op {
                Operation::Jump { condition, .. } |
                    Operation::ConditionalMove(_, _, condition) =>
                {
                    let condition = ctrl.resolve(condition);
                    for part in condition.iter_no_mem_addr() {
                        let Some((l, r)) = part.if_arithmetic_gt() else { continue };
                        for (limit, value) in [(l, r), (r, l)] {
                            let is_limit = limit.if_mem32().is_some_and(|x| x.is_global());
                            if !is_limit {
                                continue;
                            }
                            let value = value.unwrap_and_mask();
                            for i in 0..2 {
                                if value == self.args[i] {
                                    if *self.limits[i].get_or_insert(limit) != limit {
                                        // Inconsistent
                                        self.limits = [None, None];
                                        ctrl.end_analysis();
                                        return;
                                    }
                                }
                            }
                        }
                    }
                }
                Operation::Move(DestOperand::Memory(ref mem), _) => {
                    let dest = ctrl.resolve_mem(mem);
                    if !dest.is_global() {
                        return;
                    }
                    let dest = ctrl.ctx().memory(&dest);
                    for i in 0..2 {
                        if dest == self.screen_pos[i] {
                            self.screen_pos_written[i] = true;
                        }
                    }
                }
                _ => (),
            }
        }
    }

    let arg_cache = &actx.arg_cache;
    let mut analyzer = Analyzer::<E> {
        args: [arg_cache.on_entry(0), arg_cache.on_entry(1)],
        limits: [None, None],
        screen_pos: [screen_x, screen_y],
        screen_pos_written: [false, false],
        phantom: Default::default(),
    };
    let mut analysis = FuncAnalysis::new(actx.binary, actx.ctx, func);
    analysis.analyze(&mut analyzer);
    let [Some(max_x), Some(max_y)] = analyzer.limits else { return None };
    if max_x == max_y || analyzer.screen_pos_written != [true, true] {
        return None;
    }
    Some((max_x, max_y))
}

pub(crate) struct ScreenScrollBounds<'e, Va: VirtualAddress> {
    pub update_screen_scroll_bounds: Option<Va>,
    pub screen_scroll_bottom_padding_tiles: Option<Operand<'e>>,
}

pub(crate) fn analyze_screen_scroll_bounds<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    update_game_screen_size: E::VirtualAddress,
    screen_scroll_max_x: Operand<'e>,
    screen_scroll_max_y: Operand<'e>,
) -> ScreenScrollBounds<'e, E::VirtualAddress> {
    // update_game_screen_size calls set_game_screen_viewport_dimensions(w, h), which
    // calls update_screen_scroll_bounds:
    //  padding_bwpx = ((screen_scroll_bottom_padding_tiles << 5) as f32 / zoom) as i32;
    //  screen_scroll_max_y = map_height_pixels + padding_bwpx - game_screen_height_bwpx;
    //  screen_scroll_max_x = map_width_pixels - game_screen_width_bwpx;
    //  (Clamp screen_x / screen_y to new limits)
    // Check functions called by update_game_screen_size, and functions called by those,
    // for one that directly writes to both limits.
    let mut result = ScreenScrollBounds {
        update_screen_scroll_bounds: None,
        screen_scroll_bottom_padding_tiles: None,
    };
    let bump = &actx.bump;
    let mut checked = bumpvec_with_capacity(0x20, bump);
    let mut to_check = bumpvec_with_capacity(0x20, bump);
    to_check.push((update_game_screen_size, 0u8));
    let mut pos = 0;
    while let Some(&(func, depth)) = to_check.get(pos) {
        pos += 1;
        let state = screen_scroll_bounds_func(
            actx,
            func,
            screen_scroll_max_x,
            screen_scroll_max_y,
        );
        if state.wrote_limits == [true, true] {
            if depth == 0 {
                // update_game_screen_size itself is not expected to write them
                return result;
            }
            result.update_screen_scroll_bounds = Some(func);
            result.screen_scroll_bottom_padding_tiles = state.padding_tiles;
            if result.screen_scroll_bottom_padding_tiles.is_none() {
                // Assertion builds compute the padding in a function that first asserts
                // zoom > 0.
                for &call in state.calls.iter() {
                    let padding = screen_scroll_bounds_func(
                        actx,
                        call,
                        screen_scroll_max_x,
                        screen_scroll_max_y,
                    ).padding_tiles;
                    if padding.is_some() {
                        result.screen_scroll_bottom_padding_tiles = padding;
                        break;
                    }
                }
            }
            return result;
        }
        if depth < 2 {
            for &call in state.calls.iter() {
                if !checked.contains(&call) {
                    checked.push(call);
                    to_check.push((call, depth + 1));
                }
            }
        }
    }
    result
}

struct ScreenScrollBoundsFunc<'acx, 'e, E: ExecutionState<'e>> {
    calls: BumpVec<'acx, E::VirtualAddress>,
    wrote_limits: [bool; 2],
    padding_tiles: Option<Operand<'e>>,
}

fn screen_scroll_bounds_func<'acx, 'e, E: ExecutionState<'e>>(
    actx: &'acx AnalysisCtx<'e, E>,
    func: E::VirtualAddress,
    screen_scroll_max_x: Operand<'e>,
    screen_scroll_max_y: Operand<'e>,
) -> ScreenScrollBoundsFunc<'acx, 'e, E> {
    struct Analyzer<'acx, 'e, E: ExecutionState<'e>> {
        result: ScreenScrollBoundsFunc<'acx, 'e, E>,
        limits: [Operand<'e>; 2],
    }

    impl<'acx, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for Analyzer<'acx, 'e, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
            match *op {
                Operation::Call(dest) => {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        self.result.calls.push(dest);
                    }
                }
                Operation::Move(ref dest, value) => {
                    if let DestOperand::Memory(ref mem) = *dest {
                        let dest = ctrl.resolve_mem(mem);
                        if dest.is_global() {
                            let dest = ctrl.ctx().memory(&dest);
                            for i in 0..2 {
                                if dest == self.limits[i] {
                                    self.result.wrote_limits[i] = true;
                                }
                            }
                        }
                    }
                    if self.result.padding_tiles.is_none() {
                        // (padding_tiles << 5) as f32
                        let value = ctrl.resolve(value).unwrap_and_mask();
                        let padding = value.if_arithmetic_lsh_const(5)
                            .or_else(|| value.if_arithmetic_mul_const(0x20))
                            .filter(|x| x.if_mem16().is_some_and(|x| x.is_global()));
                        if let Some(padding) = padding {
                            self.result.padding_tiles = Some(padding);
                        }
                    }
                }
                _ => (),
            }
        }
    }

    let mut analyzer = Analyzer::<E> {
        result: ScreenScrollBoundsFunc {
            calls: bumpvec_with_capacity(0x10, &actx.bump),
            wrote_limits: [false, false],
            padding_tiles: None,
        },
        limits: [screen_scroll_max_x, screen_scroll_max_y],
    };
    let mut analysis = FuncAnalysis::new(actx.binary, actx.ctx, func);
    analysis.analyze(&mut analyzer);
    analyzer.result
}

pub(crate) struct CursorAnimation<'e, Va: VirtualAddress> {
    pub update_game_cursor: Option<Va>,
    pub step_menu_cursor_animation: Option<Va>,
    pub cursor_animation_next_tick: Option<Operand<'e>>,
    pub cursor_animation_frame: Option<Operand<'e>>,
}

pub(crate) fn analyze_cursor_animation<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    functions: &FunctionFinder<'_, 'e, E>,
    draw_software_cursor: E::VirtualAddress,
    decide_cursor_type: E::VirtualAddress,
    screen_scroll_max_x: Operand<'e>,
    screen_scroll_max_y: Operand<'e>,
) -> CursorAnimation<'e, E::VirtualAddress> {
    // draw_software_cursor draws frame `cursor_animation_frame % frame_count` of the
    // current cursor.
    // update_game_cursor and step_menu_cursor_animation both end with
    //  now = GetTickCount();
    //  if (now - cursor_animation_next_tick) as i32 >= 0 {
    //      cursor_animation_frame += 1;
    //      cursor_animation_next_tick = now + 100;
    //      update_software_cursor_bounds();
    //  }
    // Check functions using cursor_animation_frame for that pattern.
    // update_game_cursor also selects the cursor before that, using a scroll arrow cursor
    // if the mouse is at screen edge and screen_x / screen_y is not at the limit, and
    // decide_cursor_type otherwise. Depending on build, either the screen_scroll_max_x /
    // screen_scroll_max_y comparisons are in a separate function, or decide_cursor_type
    // is inlined, so accept either one to tell update_game_cursor apart from
    // step_menu_cursor_animation.
    let mut result = CursorAnimation {
        update_game_cursor: None,
        step_menu_cursor_animation: None,
        cursor_animation_next_tick: None,
        cursor_animation_frame: None,
    };
    let Some(frame) = cursor_animation_frame(actx, draw_software_cursor) else {
        return result;
    };
    let Some(frame_addr) = frame.if_memory()
        .and_then(|x| x.if_constant_address())
        .map(|x| E::VirtualAddress::from_u64(x)) else { return result };
    let binary = actx.binary;
    let ctx = actx.ctx;
    let funcs = functions.functions();
    let global_refs = functions.find_functions_using_global(actx, frame_addr);
    let mut matches = bumpvec_with_capacity(4, &actx.bump);
    for global_ref in global_refs.iter() {
        let use_address = global_ref.use_address;
        let entry_result = entry_of_until(binary, &funcs, use_address, |entry| {
            let mut analyzer = CursorAnimationAnalyzer::<E> {
                frame,
                use_address,
                reached_use: false,
                scroll_limits: [screen_scroll_max_x, screen_scroll_max_y],
                decide_cursor_type,
                selects_cursor: false,
                next_tick: None,
                frame_incremented: false,
                next_tick_written: false,
                found: None,
            };
            let mut analysis = FuncAnalysis::new(binary, ctx, entry);
            analysis.analyze(&mut analyzer);
            if !analyzer.reached_use {
                EntryOf::Retry
            } else if let Some(next_tick) = analyzer.found {
                EntryOf::Ok((next_tick, analyzer.selects_cursor))
            } else {
                EntryOf::Stop
            }
        }).into_option_with_entry();
        if let Some((entry, (next_tick, is_game_cursor))) = entry_result {
            if !matches.iter().any(|&(x, _, _)| x == entry) {
                matches.push((entry, next_tick, is_game_cursor));
            }
        }
    }
    let mut game_cursor = None;
    let mut menu_cursor = None;
    let mut next_tick = None;
    for &(entry, tick, is_game_cursor) in matches.iter() {
        let out = match is_game_cursor {
            true => &mut game_cursor,
            false => &mut menu_cursor,
        };
        if out.is_some() || *next_tick.get_or_insert(tick) != tick {
            // Ambiguous
            return result;
        }
        *out = Some(entry);
    }
    if game_cursor.is_some() {
        result.update_game_cursor = game_cursor;
        result.step_menu_cursor_animation = menu_cursor;
        result.cursor_animation_next_tick = next_tick;
        result.cursor_animation_frame = Some(frame);
    }
    result
}

/// Finds Mem32 global `frame` from `frame % frame_count` in draw_software_cursor.
/// 32-bit has it in a separate function that returns the current frame of the cursor.
fn cursor_animation_frame<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    draw_software_cursor: E::VirtualAddress,
) -> Option<Operand<'e>> {
    struct Analyzer<'e, E: ExecutionState<'e>> {
        result: Option<Operand<'e>>,
        inlining: bool,
        phantom: std::marker::PhantomData<E>,
    }

    impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for Analyzer<'e, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
            match *op {
                Operation::Move(_, value) => {
                    let value = ctrl.resolve(value);
                    let frame = value.iter_no_mem_addr()
                        .filter_map(|x| x.if_arithmetic(ArithOpType::Modulo))
                        .map(|x| x.0.unwrap_and_mask())
                        .find(|x| x.if_mem32().is_some_and(|x| x.is_global()));
                    if let Some(frame) = frame {
                        self.result = Some(frame);
                        ctrl.end_analysis();
                    }
                }
                Operation::Call(dest) => {
                    if self.inlining {
                        ctrl.end_analysis();
                        return;
                    }
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        self.inlining = true;
                        ctrl.analyze_with_current_state(self, dest);
                        self.inlining = false;
                        if self.result.is_some() {
                            ctrl.end_analysis();
                        }
                    }
                }
                _ => (),
            }
        }
    }

    let mut analyzer = Analyzer::<E> {
        result: None,
        inlining: false,
        phantom: Default::default(),
    };
    let mut analysis = FuncAnalysis::new(actx.binary, actx.ctx, draw_software_cursor);
    analysis.analyze(&mut analyzer);
    analyzer.result
}

struct CursorAnimationAnalyzer<'e, E: ExecutionState<'e>> {
    frame: Operand<'e>,
    use_address: E::VirtualAddress,
    reached_use: bool,
    scroll_limits: [Operand<'e>; 2],
    decide_cursor_type: E::VirtualAddress,
    /// Set if the function compares against screen scroll limits or calls
    /// decide_cursor_type.
    selects_cursor: bool,
    /// Set while analyzing the branch where `now - next_tick` was not negative.
    next_tick: Option<Operand<'e>>,
    frame_incremented: bool,
    next_tick_written: bool,
    found: Option<Operand<'e>>,
}

impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for CursorAnimationAnalyzer<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        if ctrl.instruction_contains_address(self.use_address) {
            self.reached_use = true;
        }
        match *op {
            Operation::Call(dest) => {
                if let Some(next_tick) = self.next_tick {
                    if self.frame_incremented && self.next_tick_written {
                        self.found = Some(next_tick);
                    }
                    ctrl.end_analysis();
                    return;
                }
                if ctrl.resolve_va(dest) == Some(self.decide_cursor_type) {
                    self.selects_cursor = true;
                }
                // Make GetTickCount() result Custom
                ctrl.do_call_with_result(ctx.custom(0));
            }
            Operation::Jump { condition, to } => {
                if let Some(next_tick) = self.next_tick {
                    // Tail call to update_software_cursor_bounds
                    if condition == ctx.const_1() &&
                        self.frame_incremented && self.next_tick_written
                    {
                        self.found = Some(next_tick);
                        ctrl.end_analysis();
                    }
                    return;
                }
                if self.found.is_some() {
                    return;
                }
                let condition = ctrl.resolve(condition);
                if !self.selects_cursor {
                    self.selects_cursor = condition.iter_no_mem_addr()
                        .any(|x| self.scroll_limits.contains(&x));
                }
                // ((now - next_tick) & 0x8000_0000) == 0
                let result = condition.if_arithmetic_eq_neq_zero(ctx)
                    .and_then(|x| {
                        let (l, r) = x.0.if_arithmetic_and_const(0x8000_0000)?
                            .if_arithmetic_sub()?;
                        Operand::and_masked(l).0.if_custom()?;
                        if !r.if_mem32()?.is_global() {
                            return None;
                        }
                        Some((r, x.1))
                    });
                if let Some((next_tick, eq_zero)) = result {
                    let pass_addr = match eq_zero {
                        true => ctrl.resolve_va(to),
                        false => Some(ctrl.current_instruction_end()),
                    };
                    if let Some(pass_addr) = pass_addr {
                        self.next_tick = Some(next_tick);
                        self.frame_incremented = false;
                        self.next_tick_written = false;
                        // Continue in the same function, keeping stack pointer as is
                        let exec_state = ctrl.exec_state().clone();
                        let mut analysis = FuncAnalysis::custom_state(
                            ctrl.binary(),
                            ctx,
                            pass_addr,
                            exec_state,
                            Default::default(),
                        );
                        analysis.analyze(self);
                        self.next_tick = None;
                    }
                    ctrl.end_branch();
                }
            }
            Operation::Move(DestOperand::Memory(ref mem), value) => {
                let Some(next_tick) = self.next_tick else { return };
                let dest = ctrl.resolve_mem(mem);
                if !dest.is_global() {
                    return;
                }
                let dest = ctx.memory(&dest);
                let value = ctrl.resolve(value).unwrap_and_mask();
                if dest == self.frame {
                    // frame += 1
                    self.frame_incremented = value.if_arithmetic_add_const(1)
                        .filter(|&x| x.unwrap_and_mask() == self.frame)
                        .is_some();
                } else if dest == next_tick {
                    // next_tick = now + 100
                    self.next_tick_written = value.if_arithmetic_add_const(100)
                        .and_then(|x| Operand::and_masked(x).0.if_custom())
                        .is_some();
                }
            }
            _ => (),
        }
    }
}

pub(crate) struct PaletteCycles<'e, Va: VirtualAddress> {
    pub update_palette_cycles: Option<Va>,
    pub palette_cycle_last_tick: Option<Operand<'e>>,
}

pub(crate) fn analyze_palette_cycles<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    update_ingame_hud: E::VirtualAddress,
) -> PaletteCycles<'e, E::VirtualAddress> {
    // update_ingame_hud ends with
    //  if !IsIconic(hwnd) && color_cycle_setting && !game_is_paused() {
    //      now = GetTickCount();
    //      if now - palette_cycle_last_tick >= 10 {
    //          palette_cycle_last_tick = now;
    //          update_palette_cycles();
    //      }
    //  }
    // Some builds have that in a separate function called by update_ingame_hud, with
    // update_palette_cycles being a tail call; update_ingame_hud is also obfuscated in a
    // way that scarf doesn't always get to the end of it, so check the functions it
    // calls too, starting from the last one.
    // update_palette_cycles calls step_palette_cycles(cycles, 0, 0x80) and
    // step_palette_cycles(cycles + n * size, n, 0x100), which is checked to confirm the
    // function.
    let mut result = PaletteCycles {
        update_palette_cycles: None,
        palette_cycle_last_tick: None,
    };
    let binary = actx.binary;
    let ctx = actx.ctx;
    let bump = &actx.bump;
    let mut calls = bumpvec_with_capacity(0x40, bump);
    let mut analyzer = PaletteCycleGateAnalyzer::<E> {
        result: None,
        last_tick: None,
        last_tick_written: false,
        next_custom: 0,
        calls: Some(&mut calls),
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, update_ingame_hud);
    analysis.analyze(&mut analyzer);
    let mut candidate = analyzer.result
        .filter(|&(func, _)| is_update_palette_cycles(actx, func));
    if candidate.is_none() {
        for &func in calls.iter().rev() {
            let mut analyzer = PaletteCycleGateAnalyzer::<E> {
                result: None,
                last_tick: None,
                last_tick_written: false,
                next_custom: 0,
                calls: None,
            };
            let mut analysis = FuncAnalysis::new(binary, ctx, func);
            analysis.analyze(&mut analyzer);
            if let Some((func, last_tick)) = analyzer.result {
                if is_update_palette_cycles(actx, func) {
                    candidate = Some((func, last_tick));
                    break;
                }
            }
        }
    }
    if let Some((func, last_tick)) = candidate {
        result.update_palette_cycles = Some(func);
        result.palette_cycle_last_tick = Some(last_tick);
    }
    result
}

struct PaletteCycleGateAnalyzer<'a, 'acx, 'e, E: ExecutionState<'e>> {
    /// (update_palette_cycles, palette_cycle_last_tick)
    result: Option<(E::VirtualAddress, Operand<'e>)>,
    /// Set while analyzing the branch where the gate passed.
    last_tick: Option<Operand<'e>>,
    last_tick_written: bool,
    next_custom: u32,
    /// Called functions, if they should be collected.
    calls: Option<&'a mut BumpVec<'acx, E::VirtualAddress>>,
}

impl<'a, 'acx, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    PaletteCycleGateAnalyzer<'a, 'acx, 'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        match *op {
            Operation::Call(dest) => {
                let dest = ctrl.resolve_va(dest);
                if let Some(last_tick) = self.last_tick {
                    // Inside gate branch, the first call is update_palette_cycles
                    if self.last_tick_written {
                        if let Some(dest) = dest {
                            self.result = Some((dest, last_tick));
                        }
                    }
                    ctrl.end_analysis();
                    return;
                }
                if let Some(dest) = dest {
                    if let Some(ref mut calls) = self.calls {
                        if !calls.contains(&dest) {
                            calls.push(dest);
                        }
                    }
                }
                ctrl.do_call_with_result(ctx.custom(self.next_custom));
                self.next_custom = self.next_custom.wrapping_add(1);
            }
            Operation::Jump { condition, to } => {
                if let Some(last_tick) = self.last_tick {
                    // Tail call to update_palette_cycles.
                    // (Stack pointer isn't known on 32-bit after the calls with
                    // do_call_with_result, so not checking that; the result is verified
                    // with is_update_palette_cycles anyway)
                    let is_tail_call = condition == ctx.const_1() && self.last_tick_written;
                    if is_tail_call {
                        if let Some(dest) = ctrl.resolve_va(to) {
                            self.result = Some((dest, last_tick));
                        }
                    }
                    ctrl.end_analysis();
                    return;
                }
                let condition = ctrl.resolve(condition);
                if let Some((last_tick, jump_if_pass)) = palette_cycle_gate(condition, ctx) {
                    let pass_addr = match jump_if_pass {
                        true => ctrl.resolve_va(to),
                        false => Some(ctrl.current_instruction_end()),
                    };
                    if let Some(pass_addr) = pass_addr {
                        self.last_tick = Some(last_tick);
                        self.last_tick_written = false;
                        // Continue in the same function, keeping stack pointer as is
                        let exec_state = ctrl.exec_state().clone();
                        let mut analysis = FuncAnalysis::custom_state(
                            ctrl.binary(),
                            ctx,
                            pass_addr,
                            exec_state,
                            Default::default(),
                        );
                        analysis.analyze(self);
                        self.last_tick = None;
                        if self.result.is_some() {
                            ctrl.end_analysis();
                        }
                    }
                }
            }
            Operation::Move(DestOperand::Memory(ref mem), value) => {
                let Some(last_tick) = self.last_tick else { return };
                // last_tick = now
                let dest = ctrl.resolve_mem(mem);
                if dest.is_global() && ctx.memory(&dest) == last_tick {
                    let value = ctrl.resolve(value);
                    if Operand::and_masked(value).0.if_custom().is_some() {
                        self.last_tick_written = true;
                    } else {
                        ctrl.end_analysis();
                    }
                }
            }
            Operation::Error(DisasmError::UnknownOpcode(ref bytes, _)) => {
                // Obfuscated update_ingame_hud may have `int 0x29` (__fastfail) right
                // before the gate, with nothing jumping past it; the protected binary still
                // executes the code after it, so continue there.
                if bytes[..2] == [0xcd, 0x29] {
                    ctrl.add_branch_with_current_state(ctrl.address() + 2);
                }
            }
            _ => (),
        }
    }
}

/// Checks for `(current_tick - Mem32[last_tick]) >= 10` jump condition, where current_tick
/// is a Custom call result.
/// Returns (`Mem32[last_tick]`, true if the jump is taken when the comparison is true).
fn palette_cycle_gate<'e>(
    condition: Operand<'e>,
    ctx: OperandCtx<'e>,
) -> Option<(Operand<'e>, bool)> {
    let (condition, is_eq_zero) = match condition.if_arithmetic_eq_neq_zero(ctx) {
        Some((x, is_eq)) => (x, is_eq),
        None => (condition, false),
    };
    let (l, r) = condition.if_arithmetic_gt()?;
    // `x > 9` (Same as `x >= 10`) or `10 > x`
    let (value, jump_if_gt) = if r.if_constant() == Some(9) {
        (l, true)
    } else if l.if_constant() == Some(0xa) {
        (r, false)
    } else {
        return None;
    };
    let (now, last_tick) = value.unwrap_and_mask().if_arithmetic_sub()?;
    Operand::and_masked(now).0.if_custom()?;
    if !last_tick.if_mem32().is_some_and(|x| x.is_global()) {
        return None;
    }
    // Jump is taken when comparison is false if is_eq_zero
    let jump_if_pass = jump_if_gt != is_eq_zero;
    Some((last_tick, jump_if_pass))
}

/// Checks that `func` calls a function twice, with arguments `(_, 0, 0x80)` and
/// `(_, _, 0x100)`.
fn is_update_palette_cycles<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    func: E::VirtualAddress,
) -> bool {
    struct Analyzer<'e, E: ExecutionState<'e>> {
        first_call: Option<E::VirtualAddress>,
        result: bool,
    }

    impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for Analyzer<'e, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
            if let Operation::Call(dest) = *op {
                let Some(dest) = ctrl.resolve_va(dest) else { return };
                let count = ctrl.resolve_arg_u32(2).if_constant();
                match self.first_call {
                    None => {
                        let ok = count == Some(0x80) &&
                            ctrl.resolve_arg_u32(1) == ctrl.ctx().const_0();
                        if ok {
                            self.first_call = Some(dest);
                        }
                    }
                    Some(first) => {
                        if first == dest && count == Some(0x100) {
                            self.result = true;
                            ctrl.end_analysis();
                        }
                    }
                }
            }
        }
    }

    let mut analyzer = Analyzer::<E> {
        first_call: None,
        result: false,
    };
    let mut analysis = FuncAnalysis::new(actx.binary, actx.ctx, func);
    analysis.analyze(&mut analyzer);
    analyzer.result
}

pub(crate) fn init_ingame_ui<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    functions: &FunctionFinder<'_, 'e, E>,
    init_statlb: E::VirtualAddress,
    is_replay: Operand<'e>,
) -> InitIngameUi<'e, E::VirtualAddress> {
    let mut result = InitIngameUi {
        init_ingame_ui: None,
        init_obs_ui: None,
        load_consoles: None,
        init_consoles: None,
        get_ui_consoles: None,
        ui_consoles: None,
        observer_ui: None,
    };

    let binary = actx.binary;
    let ctx = actx.ctx;
    let bump = &actx.bump;

    let callers = functions.find_callers(actx, init_statlb);
    let funcs = functions.functions();
    for caller in callers {
        let entry_of_result = entry_of_until(binary, &funcs, caller, |entry| {
            let mut analyzer = InitIngameUiAnalyzer {
                result: &mut result,
                rdata: actx.binary_sections.rdata,
                init_statlb,
                is_replay,
                state: InitIngameUiState::IsReplayJump,
                call_tracker: CallTracker::with_capacity(actx, 0x1000_0000, 0x20),
                console_func_candidates: bumpvec_with_capacity(0x8, bump),
                ui_consoles_state: None,
                entry_of: EntryOf::Retry,
                verify_limit: 0,
                was_replay_func: false,
                was_obs_ui_alloc: false,
                last_call: None,
            };
            let mut analysis = FuncAnalysis::new(binary, ctx, entry);
            analysis.analyze(&mut analyzer);
            analyzer.entry_of
        });
        match entry_of_result {
            EntryOfResult::Ok(func, ()) | EntryOfResult::Entry(func) => {
                result.init_ingame_ui = Some(func);
                break;
            }
            EntryOfResult::None => (),
        }
    }

    result
}

#[allow(bad_style)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum InitIngameUiState {
    /// Follow jump is_replay == true
    /// (Though keep false path for later)
    IsReplayJump,
    /// Check for subfunction is_replay_or_local_player_obs
    CheckReplayJumpFunc,
    /// Should be first call after is_replay == true
    InitObsUi,
    /// Similar to IsReplayJump, init_obs_ui should also check for
    /// is_replay_or_local_player_obs first
    VerifyInitObsUi_ReplayJump,
    /// Verify from finding large malloc call (0x500+ bytes) which gets stored to
    /// observer_ui global
    VerifyInitObsUi,
    /// Check for the large malloc call if it wasn't inlined in init_obs_ui, and
    /// the child function should return that.
    VerifyInitObsUi_AllocChild,
    /// Take the is_replay == false path and
    /// find load_consoles(this = ui_consoles) followed by init_consoles(this = ui_consoles)
    /// Stop if reaching init_obs_ui call
    UiConsoles,
}

struct InitIngameUiAnalyzer<'e, 'acx, 'a, E: ExecutionState<'e>> {
    result: &'a mut InitIngameUi<'e, E::VirtualAddress>,
    rdata: &'e BinarySection<E::VirtualAddress>,
    is_replay: Operand<'e>,
    init_statlb: E::VirtualAddress,
    entry_of: EntryOf<()>,
    state: InitIngameUiState,
    call_tracker: CallTracker<'acx, 'e, E>,
    console_func_candidates: BumpVec<'acx, (Operand<'e>, E::VirtualAddress)>,
    ui_consoles_state: Option<(E, E::VirtualAddress)>,
    verify_limit: u8,
    was_replay_func: bool,
    was_obs_ui_alloc: bool,
    last_call: Option<E::VirtualAddress>,
}

impl<'e: 'acx, 'acx, 'a, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    InitIngameUiAnalyzer<'e, 'acx, 'a, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        if let Operation::Call(dest) = *op {
            if let Some(dest) = ctrl.resolve_va(dest) {
                if dest == self.init_statlb {
                    self.entry_of = EntryOf::Stop;
                    ctrl.end_analysis();
                }
            }
        }
        if self.verify_limit != 0 {
            match *op {
                Operation::Call(..) | Operation::Jump { .. } => {
                    self.verify_limit -= 1;
                    if self.verify_limit == 0 {
                        ctrl.end_analysis();
                        return;
                    }
                }
                _ => (),
            }
        }
        match self.state {
            InitIngameUiState::IsReplayJump | InitIngameUiState::VerifyInitObsUi_ReplayJump => {
                if let Operation::Call(dest) = *op {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        if self.state == InitIngameUiState::IsReplayJump {
                            // Check for obs ui here too since the console func is not always
                            // inlined.
                            // If this results in obs ui being found then assume that previous
                            // call was init_consoles and go back to it.
                            if self.check_obs_ui_verify(ctrl, dest) {
                                if let Some(last) = self.last_call {
                                    self.state = InitIngameUiState::UiConsoles;
                                    ctrl.analyze_with_current_state(self, last);
                                }
                                ctrl.end_analysis();
                                return;
                            } else {
                                self.state = InitIngameUiState::IsReplayJump;
                            }
                            self.last_call = Some(dest);
                        }
                        self.call_tracker.add_call(ctrl, dest);
                    }
                } else if let Operation::Jump { condition, to } = *op {
                    let condition = ctrl.resolve(condition);
                    let jump_if_replay = condition.if_arithmetic_eq_neq_zero(ctx)
                        .and_then(|(op, eq_zero)| {
                            let op = Operand::and_masked(op).0;
                            if op == self.is_replay {
                                Some(!eq_zero)
                            } else if let Some(custom) = op.if_custom() {
                                if self.check_is_replay_func(ctrl, custom) {
                                    Some(!eq_zero)
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        });
                    if let Some(jump_if_replay) = jump_if_replay {
                        if let Some(to) = ctrl.resolve_va(to) {
                            let (replay_branch, other) = match jump_if_replay {
                                true => (to, ctrl.current_instruction_end()),
                                false => (ctrl.current_instruction_end(), to),
                            };
                            if self.state == InitIngameUiState::IsReplayJump {
                                let state = ctrl.exec_state();
                                self.ui_consoles_state = Some((state.clone(), other));
                                self.state = InitIngameUiState::InitObsUi;
                            } else {
                                self.state = InitIngameUiState::VerifyInitObsUi;
                            }
                            ctrl.continue_at_address(replay_branch);
                        }
                    }
                }
            }
            InitIngameUiState::CheckReplayJumpFunc => {
                if let Operation::Call(..) = *op {
                    ctrl.end_analysis();
                } else if let Operation::Jump { condition, to } = *op {
                    let condition = ctrl.resolve(condition);
                    if let Some((op, eq_zero)) = condition.if_arithmetic_eq_neq_zero(ctx) {
                        if op == self.is_replay {
                            self.was_replay_func = true;
                            ctrl.clear_unchecked_branches();
                            ctrl.continue_at_neq_address(eq_zero, to);
                        }
                    }
                } else if let Operation::Return(..) = *op {
                    if self.was_replay_func {
                        let ret = ctrl.resolve_register(0);
                        if ctx.and_const(ret, 0xff) != ctx.const_1() {
                            self.was_replay_func = false;
                        }
                        ctrl.end_analysis();
                    }
                }
            }
            InitIngameUiState::InitObsUi => {
                if let Operation::Call(dest) = *op {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        if self.check_obs_ui_verify(ctrl, dest) {
                            ctrl.clear_unchecked_branches();
                            ctrl.end_branch();
                            if let Some((exec, addr)) = self.ui_consoles_state.take() {
                                ctrl.add_branch_with_state(addr, exec, Default::default());
                                self.state = InitIngameUiState::UiConsoles;
                            }
                        } else {
                            self.state = InitIngameUiState::InitObsUi;
                        }
                    }
                }
            }
            InitIngameUiState::VerifyInitObsUi => {
                if let Operation::Call(dest) = *op {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        if self.seems_obs_ui_alloc_call(ctrl) {
                            ctrl.clear_unchecked_branches();
                            ctrl.do_call_with_result(ctx.custom(0));
                            return;
                        } else {
                            let this = ctrl.resolve_register(1);
                            if this.if_custom() == Some(0) {
                                // Assume to be constructor call returning this
                                ctrl.do_call_with_result(this);
                                return;
                            }
                        }
                        self.call_tracker.add_call(ctrl, dest);
                    }
                } else if let Operation::Move(DestOperand::Memory(ref mem), value) = *op {
                    if mem.size == E::WORD_SIZE {
                        let value = ctrl.resolve(value);
                        let mem = ctrl.resolve_mem(mem);
                        let (mem_base, mem_offset) = mem.address();
                        if let Some(custom) = value.if_custom() {
                            if mem.is_global() {
                                if custom == 0 {
                                    self.result.observer_ui = Some(ctx.memory(&mem));
                                    ctrl.end_analysis();
                                } else {
                                    // Memory allocation / construction may be in a child
                                    // func, check that
                                    if self.check_obs_ui_alloc_child(ctrl, custom) {
                                        self.result.observer_ui = Some(ctx.memory(&mem));
                                        ctrl.end_analysis();
                                    }
                                }
                            }
                        } else if let Some(custom) = ctrl.if_mem_word_offset(value, 0)
                            .and_then(|x| x.if_custom())
                        {
                            // Also accept child function returning ObserverUi **
                            if self.check_obs_ui_alloc_child(ctrl, custom) {
                                self.result.observer_ui = Some(ctx.memory(&mem));
                                ctrl.end_analysis();
                            }
                        } else if mem_base.if_custom() == Some(0) && mem_offset == 0 {
                            if let Some(c) = value.if_constant() {
                                if self.rdata.contains(E::VirtualAddress::from_u64(c)) {
                                    // Assuming inlined constructor which moves vtable
                                    // to observer_ui
                                    // (Could check the value to actually be vtable too though)
                                    self.verify_limit = 0;
                                }
                            }
                        }
                    }
                }
            }
            InitIngameUiState::VerifyInitObsUi_AllocChild => {
                if let Operation::Call(..) = *op {
                    if self.seems_obs_ui_alloc_call(ctrl) {
                        ctrl.do_call_with_result(ctx.custom(1));
                        self.verify_limit = 0;
                    } else {
                        let this = ctrl.resolve_register(1);
                        if this.if_custom() == Some(1) {
                            // Assume to be constructor call returning this
                            ctrl.do_call_with_result(this);
                        }
                    }
                } else if let Operation::Return(..) = *op {
                    // This child function does not return pointer to
                    // obs ui, but writes it to arg1 ObserverUi ** and returns that.
                    // Probably just unique_ptr ABI limitation, so check for both
                    // ObserverUi ** and ObserverUi * in case it ever changes.
                    let ret = ctrl.resolve_register(0);
                    self.was_obs_ui_alloc = ret.if_custom() == Some(1) ||
                        ctrl.read_memory(&ctx.mem_access(ret, 0, E::WORD_SIZE))
                            .if_custom() == Some(1);
                    if self.was_obs_ui_alloc {
                        ctrl.end_analysis();
                    }
                }
            }
            InitIngameUiState::UiConsoles => {
                let check_end = if let Operation::Call(dest) = *op {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        if Some(dest) == self.result.init_obs_ui {
                            true
                        } else {
                            let this = ctrl.resolve_register(1);
                            self.console_func_candidates.push((this, dest));
                            self.call_tracker.add_call(ctrl, dest);
                            false
                        }
                    } else {
                        false
                    }
                } else if let Operation::Return(..) = *op {
                    true
                } else {
                    false
                };
                if check_end {
                    // console_func_candidates should contain
                    // two different function calls with same `this`.
                    for (i, &(this, func)) in
                        self.console_func_candidates.iter().enumerate()
                    {
                        if this.if_custom().is_some() || is_global(this) {
                            if let Some(&(_, other)) =
                                self.console_func_candidates[i + 1..].iter()
                                .find(|x| x.0 == this && x.1 != func)
                            {
                                self.result.load_consoles = Some(func);
                                self.result.init_consoles = Some(other);
                                self.result.ui_consoles =
                                    Some(self.call_tracker.resolve_calls(this));
                                if let Some(c) = this.if_custom() {
                                    if let Some(func) = self.call_tracker.custom_id_to_func(c) {
                                        self.result.get_ui_consoles = Some(func);
                                    }
                                }
                            }
                        }
                    }
                    ctrl.end_analysis();
                    return;
                }
            }
        }
    }
}

impl<'e: 'acx, 'acx, 'a, E: ExecutionState<'e>> InitIngameUiAnalyzer<'e, 'acx, 'a, E> {
    /// Returns true if this is a function returning nonzero constant when
    /// is_replay is set. (In effect called for is_replay_or_local_user_obs though)
    fn check_is_replay_func(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, custom: u32) -> bool {
        self.call_tracker.custom_id_to_func(custom)
            .and_then(|func| {
                let old_state = self.state;
                self.state = InitIngameUiState::CheckReplayJumpFunc;
                let old_verify_limit = self.verify_limit;
                self.verify_limit = 4;
                self.was_replay_func = false;
                ctrl.analyze_with_current_state(self, func);
                self.state = old_state;
                self.verify_limit = old_verify_limit;
                Some(self.was_replay_func)
            })
            .unwrap_or(false)
    }

    fn check_obs_ui_verify(
        &mut self,
        ctrl: &mut Control<'e, '_, '_, Self>,
        dest: E::VirtualAddress,
    ) -> bool {
        self.state = InitIngameUiState::VerifyInitObsUi_ReplayJump;
        let old_verify_limit = self.verify_limit;
        self.verify_limit = 10;
        ctrl.analyze_with_current_state(self, dest);
        self.verify_limit = old_verify_limit;
        if self.result.observer_ui.is_some() {
            self.result.init_obs_ui = Some(dest);
            self.entry_of = EntryOf::Ok(());
            true
        } else {
            false
        }
    }

    /// Returns true if `custom` is calling a function that seems like allocating obs ui
    /// and returning it
    fn check_obs_ui_alloc_child(
        &mut self,
        ctrl: &mut Control<'e, '_, '_, Self>,
        custom: u32,
    ) -> bool {
        self.call_tracker.custom_id_to_func(custom)
            .and_then(|func| {
                let old_state = self.state;
                self.was_obs_ui_alloc = false;
                self.state = InitIngameUiState::VerifyInitObsUi_AllocChild;
                let old_verify_limit = self.verify_limit;
                self.verify_limit = 4;
                ctrl.analyze_with_current_state(self, func);
                self.state = old_state;
                self.verify_limit = old_verify_limit;
                Some(self.was_obs_ui_alloc)
            })
            .unwrap_or(false)
    }

    fn seems_obs_ui_alloc_call(&mut self, ctrl: &mut Control<'e, '_, '_, Self>) -> bool {
        let arg1 = ctrl.resolve_arg(0);
        if let Some(c) = arg1.if_constant() {
            c > 0x400 && c < 0x1000
        } else {
            false
        }
    }
}

pub(crate) fn analyze_game_screen_lclick<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    is_targeting: Operand<'e>,
    is_placing_building: Operand<'e>,
    global_event_handlers: Operand<'e>,
    game_screen_lclick: E::VirtualAddress,
) -> GameScreenLClick<'e, E::VirtualAddress> {
    let mut result = GameScreenLClick {
        stop_targeting: None,
        place_building: None,
        select_mouse_up: None,
        select_mouse_move: None,
        clip_cursor: None,
        game_screen_rect_winpx: None,
        on_clip_cursor_end: None,
        select_start_x: None,
        select_start_y: None,
        is_selecting: None,
    };

    let binary = actx.binary;
    let ctx = actx.ctx;

    let mut analyzer = GameScreenLClickAnalyzer {
        result: &mut result,
        arg_cache: &actx.arg_cache,
        is_targeting,
        is_placing_building,
        global_event_handlers_first: ctx.mem_access(global_event_handlers, 0, E::WORD_SIZE),
        state: GameScreenLClickState::IsTargetingJump,
        call_tracker: CallTracker::with_capacity(actx, 0x1000_0000, 0x20),
        stop_targeting_entry: E::VirtualAddress::from_u64(0),
        stop_targeting_inline_depth: 0,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, game_screen_lclick);
    analysis.analyze(&mut analyzer);

    result
}

#[allow(bad_style)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum GameScreenLClickState {
    /// Check for is_targeting jump, follow true branch
    IsTargetingJump,
    /// Should be the first branch afterwards
    StopTargeting,
    /// stop_targeting should write `is_targeting = 0` at start
    VerifyStopTargeting,
    /// Same but for is_placing_building
    IsPlacingBuildingJump,
    /// place_building(0, 0, 1)
    PlaceBuilding,
    /// Next call, should have clip_cursor(game_screen_rect_winpx)
    ClipCursor,
    /// Writes to global variables:
    /// clip_end_callback = func
    ///     func should just write is_selecting = 0
    /// global_event_handlers[5] = select_mouse_up
    /// global_event_handlers[3] = select_mouse_move
    /// select_start_x = arg1.x12
    /// select_start_y = arg1.x14
    GlobalWrites,
    VerifyClipEndCallback,
}

struct GameScreenLClickAnalyzer<'e, 'acx, 'a, E: ExecutionState<'e>> {
    result: &'a mut GameScreenLClick<'e, E::VirtualAddress>,
    arg_cache: &'a ArgCache<'e, E>,
    is_targeting: Operand<'e>,
    is_placing_building: Operand<'e>,
    global_event_handlers_first: MemAccess<'e>,
    state: GameScreenLClickState,
    call_tracker: CallTracker<'acx, 'e, E>,
    /// stop_targeting may be just jump to another instruction, register
    /// the jump target as real stop_targeting.
    stop_targeting_entry: E::VirtualAddress,
    stop_targeting_inline_depth: u8,
}

impl<'e: 'acx, 'acx, 'a, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    GameScreenLClickAnalyzer<'e, 'acx, 'a, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        match self.state {
            GameScreenLClickState::IsTargetingJump |
                GameScreenLClickState::IsPlacingBuildingJump =>
            {
                match *op {
                    Operation::Call(dest) => {
                        if let Some(dest) = ctrl.resolve_va(dest) {
                            self.call_tracker.add_call(ctrl, dest);
                        }
                    }
                    Operation::Jump { condition, to } => {
                        let condition = self.call_tracker.resolve_calls(ctrl.resolve(condition));
                        let compare = if self.state == GameScreenLClickState::IsTargetingJump {
                            self.is_targeting
                        } else {
                            self.is_placing_building
                        };
                        let ok = condition.if_arithmetic_eq_neq_zero(ctx)
                            .filter(|x| x.0 == compare)
                            .map(|x| x.1);
                        if let Some(jump_if_zero) = ok {
                            ctrl.clear_unchecked_branches();
                            ctrl.continue_at_neq_address(jump_if_zero, to);
                            if self.state == GameScreenLClickState::IsTargetingJump {
                                self.state = GameScreenLClickState::StopTargeting;
                            } else {
                                self.state = GameScreenLClickState::PlaceBuilding;
                            }
                        }
                    }
                    _ => (),
                }
            }
            GameScreenLClickState::StopTargeting | GameScreenLClickState::PlaceBuilding => {
                match *op {
                    Operation::Call(dest) => {
                        if let Some(dest) = ctrl.resolve_va(dest) {
                            let ok = if self.state == GameScreenLClickState::StopTargeting {
                                self.verify_stop_targeting(ctrl, dest)
                            } else {
                                Some(dest).filter(|_| {
                                    let zero = ctx.const_0();
                                    let one = ctx.const_1();
                                    [zero, zero, one]
                                        .iter().enumerate()
                                        .all(|(i, &expected)| {
                                            ctrl.resolve_arg_u8(i as u8) == expected
                                        })
                                })
                            };
                            if let Some(dest) = ok {
                                if self.state == GameScreenLClickState::StopTargeting {
                                    self.result.stop_targeting = Some(dest);
                                    self.state = GameScreenLClickState::IsPlacingBuildingJump;
                                } else {
                                    self.result.place_building = Some(dest);
                                    self.state = GameScreenLClickState::ClipCursor;
                                }
                            }
                            self.call_tracker.add_call(ctrl, dest);
                        }
                    }
                    Operation::Jump { .. } => {
                        // Go back
                        self.state = if self.state == GameScreenLClickState::StopTargeting {
                            GameScreenLClickState::IsTargetingJump
                        } else {
                            GameScreenLClickState::IsPlacingBuildingJump
                        };
                        self.operation(ctrl, op);
                    }
                    _ => (),
                }
            }
            GameScreenLClickState::VerifyStopTargeting => {
                match *op {
                    Operation::Call(..) | Operation::Return(..) => {
                        // Sometimes depending on inlining, this calls
                        // stop_targeting_inner1(0), where arg1 selects
                        // whether to return targeted_order_ground or _unit
                        // But it is only caller and discards the value.
                        // And then stop_targeting_inner1 can even call stop_targeting_inner2..
                        if self.stop_targeting_inline_depth < 2 {
                            if let Operation::Call(dest) = *op {
                                if let Some(dest) = ctrl.resolve_va(dest) {
                                    let this_func = self.stop_targeting_entry;
                                    self.stop_targeting_inline_depth += 1;
                                    let ok = self.verify_stop_targeting(ctrl, dest).is_some();
                                    self.stop_targeting_inline_depth -= 1;
                                    if ok {
                                        self.stop_targeting_entry = this_func;
                                        ctrl.end_analysis();
                                        return;
                                    }
                                }
                            }
                        }
                        self.stop_targeting_entry = E::VirtualAddress::from_u64(0);
                        ctrl.end_analysis();
                    }
                    Operation::Move(DestOperand::Memory(ref mem), value) => {
                        let value = ctrl.resolve(value);
                        if value == ctx.const_0() {
                            let mem = ctrl.resolve_mem(mem);
                            if Some(&mem) == self.is_targeting.if_memory() {
                                // Ok; not zeroing stop_targeting_entry
                                // signals to caller that this was success.
                                ctrl.end_analysis();
                            }
                        }
                    }
                    Operation::Jump { condition, to } => {
                        if ctrl.address() == self.stop_targeting_entry &&
                            condition == ctx.const_1()
                        {
                            if let Some(to) = ctrl.resolve_va(to) {
                                // Func just redirects to another, consider
                                // the redirected-to function the real stop_targeting
                                self.stop_targeting_entry = to;
                                return;
                            }
                        }
                        // Other kind of jump; fail analysis unless it is assertion
                        // `is_targeting != 0` or `command_user == unique_player_id`
                        let condition = ctrl.resolve(condition);
                        let seems_assert = condition.if_arithmetic_eq_neq()
                            .and_then(|(l, r, eq)| {
                                if r == ctx.const_0() && l == self.is_targeting {
                                    Some(!eq)
                                } else if l.if_mem32().is_some() &&
                                    r.if_mem32().is_some() &&
                                    is_global(l) && is_global(r)
                                {
                                    Some(eq)
                                } else {
                                    None
                                }
                            });
                        if let Some(eq) = seems_assert {
                            ctrl.continue_at_eq_address(eq, to);
                        } else {
                            self.stop_targeting_entry = E::VirtualAddress::from_u64(0);
                            ctrl.end_analysis();
                        }
                    }
                    _ => (),
                }
            }
            GameScreenLClickState::ClipCursor => {
                if let Operation::Call(dest) = *op {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        let arg1 = ctrl.resolve_arg(0);
                        if is_global(arg1) {
                            self.result.game_screen_rect_winpx = Some(arg1);
                            self.result.clip_cursor = Some(dest);
                            self.state = GameScreenLClickState::GlobalWrites;
                        }
                    }
                }
            }
            GameScreenLClickState::GlobalWrites => {
                if let Operation::Move(DestOperand::Memory(ref dest), value) = *op {
                    let mut result_changed = false;
                    let dest = ctrl.resolve_mem(dest);
                    let value = ctrl.resolve(value);
                    if dest.size == E::WORD_SIZE {
                        if let Some(value) = value.if_constant() {
                            let value = E::VirtualAddress::from_u64(value);
                            if dest == self.global_event_handlers_first.with_offset(
                                E::VirtualAddress::SIZE as u64 * 3
                            ) {
                                self.result.select_mouse_move = Some(value);
                                result_changed = true;
                            } else if dest == self.global_event_handlers_first.with_offset(
                                E::VirtualAddress::SIZE as u64 * 5
                            ) {
                                self.result.select_mouse_up = Some(value);
                                result_changed = true;
                            } else if self.result.is_selecting.is_none() {
                                if self.verify_clip_end_callback(ctrl, value) {
                                    self.result.on_clip_cursor_end = Some(ctx.memory(&dest));
                                    result_changed = true;
                                }
                            }
                        }
                    }
                    if !result_changed {
                        if let Some(mem) = value.if_mem16() {
                            let (base, offset) = mem.address();
                            if base == self.arg_cache.on_entry(0) && dest.is_global() {
                                let xy_offset = E::struct_layouts().event_mouse_xy();
                                if offset == xy_offset {
                                    self.result.select_start_x = Some(ctx.memory(&dest));
                                    result_changed = true;
                                } else if offset == xy_offset + 2 {
                                    self.result.select_start_y = Some(ctx.memory(&dest));
                                    result_changed = true;
                                }
                            }
                        }
                    }
                    if result_changed {
                        let done = self.result.select_mouse_up.is_some() &&
                            self.result.select_mouse_move.is_some() &&
                            self.result.select_start_x.is_some() &&
                            self.result.select_start_y.is_some() &&
                            self.result.is_selecting.is_some();
                        if done {
                            ctrl.end_analysis();
                        }
                    }
                }
            }
            GameScreenLClickState::VerifyClipEndCallback => {
                match *op {
                    Operation::Call(..) | Operation::Jump { .. } => {
                        self.result.is_selecting = None;
                        ctrl.end_analysis();
                    }
                    Operation::Move(DestOperand::Memory(ref mem), value) => {
                        let value = ctrl.resolve(value);
                        if value == ctx.const_0() {
                            if self.result.is_selecting.is_some() {
                                self.result.is_selecting = None;
                                ctrl.end_analysis();
                            } else {
                                self.result.is_selecting =
                                    Some(ctx.memory(&ctrl.resolve_mem(mem)));
                            }
                        }
                    }
                    _ => (),
                }
            }
        }
    }
}

impl<'e: 'acx, 'acx, 'a, E: ExecutionState<'e>> GameScreenLClickAnalyzer<'e, 'acx, 'a, E> {
    fn verify_stop_targeting(
        &mut self,
        ctrl: &mut Control<'e, '_, '_, Self>,
        dest: E::VirtualAddress,
    ) -> Option<E::VirtualAddress> {
        let old_state = self.state;
        self.state = GameScreenLClickState::VerifyStopTargeting;
        self.stop_targeting_entry = dest;
        ctrl.analyze_with_current_state(self, dest);
        self.state = old_state;
        Some(self.stop_targeting_entry).filter(|x| x.as_u64() != 0)
    }

    fn verify_clip_end_callback(
        &mut self,
        ctrl: &mut Control<'e, '_, '_, Self>,
        dest: E::VirtualAddress,
    ) -> bool {
        let old_state = self.state;
        self.state = GameScreenLClickState::VerifyClipEndCallback;
        ctrl.analyze_with_current_state(self, dest);
        self.state = old_state;
        self.result.is_selecting.is_some()
    }
}

pub(crate) fn analyze_select_mouse_up<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    reset_ui_event_handlers: E::VirtualAddress,
    game_screen_lclick: E::VirtualAddress,
) -> SelectMouseUp<E::VirtualAddress> {
    let mut result = SelectMouseUp {
        decide_cursor_type: None,
        set_current_cursor_type: None,
        select_units: None,
    };

    let binary = actx.binary;
    let ctx = actx.ctx;
    let bump = &actx.bump;

    let mut analyzer = SelectMouseUpAnalyzer {
        result: &mut result,
        reset_ui_event_handlers,
        state: SelectMouseUpState::ResetUiEventHandlers,
        call_tracker: CallTracker::with_capacity(actx, 0x1000_0000, 0x20),
        inline_depth: 0,
        eq_one_comparisons: bumpvec_with_capacity(0x20, bump),
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, game_screen_lclick);
    analysis.analyze(&mut analyzer);

    result
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum SelectMouseUpState {
    /// select_mouse_up should just do
    /// ..
    /// reset_ui_event_handlers();
    /// set_current_cursor_type(decide_cursor_type(), 0u8);
    /// just taking first call which takes another call as an argument
    /// ..
    ResetUiEventHandlers,
    SetCurrentCursorType,
    /// Find func(x, _, 1, 1), if it calls another func(x, _, 1, 1)
    /// then use that.
    /// x should be a value that was compared against 1 before
    SelectUnits,
}

struct SelectMouseUpAnalyzer<'e, 'acx, 'a, E: ExecutionState<'e>> {
    result: &'a mut SelectMouseUp<E::VirtualAddress>,
    reset_ui_event_handlers: E::VirtualAddress,
    state: SelectMouseUpState,
    call_tracker: CallTracker<'acx, 'e, E>,
    inline_depth: u8,
    eq_one_comparisons: BumpVec<'acx, Operand<'e>>,
}

impl<'e, 'acx, 'a, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    SelectMouseUpAnalyzer<'e, 'acx, 'a, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match self.state {
            SelectMouseUpState::ResetUiEventHandlers |
                SelectMouseUpState::SetCurrentCursorType =>
            {
                if let Operation::Call(dest) = *op {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        match self.state {
                            SelectMouseUpState::ResetUiEventHandlers => {
                                if dest == self.reset_ui_event_handlers {
                                    self.state = SelectMouseUpState::SetCurrentCursorType;
                                    ctrl.clear_unchecked_branches();
                                }
                            }
                            _ => {
                                let arg1 = ctrl.resolve_arg(0);
                                if let Some(c) = Operand::and_masked(arg1).0.if_custom() {
                                    if let Some(func) = self.call_tracker.custom_id_to_func(c) {
                                        self.result.decide_cursor_type = Some(func);
                                        self.result.set_current_cursor_type = Some(dest);
                                        self.state = SelectMouseUpState::SelectUnits;
                                    }
                                }
                                self.call_tracker.add_call(ctrl, dest);
                            }
                        }
                    }
                }
            }
            SelectMouseUpState::SelectUnits => {
                let ctx = ctrl.ctx();
                if let Operation::Call(dest) = *op {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        let arg1 = ctrl.resolve_arg(0);
                        let arg3 = ctrl.resolve_arg_u8(2);
                        let arg4 = ctrl.resolve_arg_u8(3);
                        let ok = arg3 == ctx.const_1() &&
                            arg4 == ctx.const_1() &&
                            self.eq_one_comparisons.contains(&Operand::and_masked(arg1).0);
                        if ok {
                            if self.inline_depth < 3 {
                                self.inline_depth += 1;
                                ctrl.analyze_with_current_state(self, dest);
                                self.inline_depth -= 1;
                            }
                            if self.result.select_units.is_none() {
                                self.result.select_units = Some(dest);
                                ctrl.end_analysis();
                                return;
                            }
                        } else {
                            // Allow inlining once to multi_select(global_arr)
                            if self.inline_depth == 0 {
                                if is_global(arg1) {
                                    self.inline_depth += 1;
                                    ctrl.analyze_with_current_state(self, dest);
                                    self.inline_depth -= 1;
                                    if self.result.select_units.is_some() {
                                        ctrl.end_analysis();
                                        return;
                                    }
                                }
                            }
                        }
                        self.call_tracker.add_call(ctrl, dest);
                    }
                } else if let Operation::Jump { condition, .. } = *op {
                    let condition = ctrl.resolve(condition);
                    let eq_one = condition.if_arithmetic_eq_neq()
                        .filter(|x| x.1 == ctx.const_1())
                        .map(|x| x.0);
                    if let Some(eq_one) = eq_one {
                        let no_mask = Operand::and_masked(eq_one).0;
                        if no_mask.if_custom().is_some() {
                            self.eq_one_comparisons.push(no_mask);
                        }
                    }
                }
            }
        }
    }
}

pub(crate) fn analyze_update_game_screen_size<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    update_game_screen_size: E::VirtualAddress,
) -> UpdateGameScreenSize<'e> {
    let mut result = UpdateGameScreenSize {
        update_mode: None,
        game_screen_height_ratio: None,
    };

    let binary = actx.binary;
    let ctx = actx.ctx;

    let mut analyzer = UpdateGameScreenSizeAnalyzer::<E> {
        result: &mut result,
        state: UpdateGameScreenSizeState::UpdateMode,
        phantom: Default::default(),
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, update_game_screen_size);
    analysis.analyze(&mut analyzer);

    result
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum UpdateGameScreenSizeState {
    /// Find update_mode == 2 jump, follow that
    UpdateMode,
    /// match against f32 `x / (y * ratio)`
    HeightRatio,
}

struct UpdateGameScreenSizeAnalyzer<'e, 'a, E: ExecutionState<'e>> {
    result: &'a mut UpdateGameScreenSize<'e>,
    state: UpdateGameScreenSizeState,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'e, 'a, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    UpdateGameScreenSizeAnalyzer<'e, 'a, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match self.state {
            UpdateGameScreenSizeState::UpdateMode => {
                if let Operation::Jump { condition, to } = *op {
                    let condition = ctrl.resolve(condition);
                    let ok = condition.if_arithmetic_eq_neq()
                        .filter(|x| x.1.if_constant() == Some(2) && is_global(x.0));
                    if let Some((var, _, eq)) = ok {
                        self.result.update_mode = Some(var);
                        self.state = UpdateGameScreenSizeState::HeightRatio;
                        ctrl.clear_unchecked_branches();
                        ctrl.continue_at_eq_address(eq, to);
                    }
                }
            }
            UpdateGameScreenSizeState::HeightRatio => {
                if let Operation::Move(_, value) = *op {
                    if let Some((_, r)) = if_f32_div(value) {
                        let r = ctrl.resolve(r);
                        if let Some((l, r)) = r.if_arithmetic_float(ArithOpType::Mul) {
                            let mut result = None;
                            if is_global(l) {
                                if !is_global(r) {
                                    result = Some(l);
                                }
                            } else if is_global(r) {
                                if !is_global(l) {
                                    result = Some(r);
                                }
                            }
                            if let Some(result) = result {
                                self.result.game_screen_height_ratio = Some(result);
                                ctrl.end_analysis();
                            }
                        }
                    }
                }
            }
        }
    }
}

pub(crate) fn analyze_talking_portrait_action<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    trigger_actions: E::VirtualAddress,
) -> TalkingPortrait<E::VirtualAddress> {
    let mut result = TalkingPortrait {
        trigger_talking_portrait: None,
        show_portrait: None,
    };

    let binary = actx.binary;
    let ctx = actx.ctx;
    let action_ptr = trigger_actions + E::VirtualAddress::SIZE * 0x1d;
    let action = match binary.read_address(action_ptr) {
        Ok(o) => o,
        Err(_) => return result,
    };

    let mut analyzer = TalkingPortraitAnalyzer::<E> {
        result: &mut result,
        state: TalkingPortraitState::Init,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, action);
    analysis.analyze(&mut analyzer);

    result
}

struct TalkingPortraitAnalyzer<'e, 'a, E: ExecutionState<'e>> {
    result: &'a mut TalkingPortrait<E::VirtualAddress>,
    state: TalkingPortraitState,
}

enum TalkingPortraitState {
    /// Find trigger_talking_portrait(_, -1, _, -1)
    Init,
    /// Inside trigger_talking_portrait, find show_portrait(0, _, 2u32)
    ShowPortrait,
}

impl<'e, 'a, E: ExecutionState<'e>> scarf::Analyzer<'e> for TalkingPortraitAnalyzer<'e, 'a, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Call(dest) = *op {
            if let Some(dest) = ctrl.resolve_va(dest) {
                match self.state {
                    TalkingPortraitState::Init => {
                        let ok = ctrl.resolve_arg_u32(1).if_constant() == Some(0xffff_ffff) &&
                            ctrl.resolve_arg_u32(2).if_constant() == Some(0xffff_ffff);
                        if ok {
                            self.result.trigger_talking_portrait = Some(dest);
                            self.state = TalkingPortraitState::ShowPortrait;
                            ctrl.analyze_with_current_state(self, dest);
                            ctrl.end_analysis();
                        }
                    }
                    TalkingPortraitState::ShowPortrait => {
                        let ctx = ctrl.ctx();
                        let ok = ctrl.resolve_arg(0) == ctx.const_0() &&
                            ctrl.resolve_arg_u32(2).if_constant() == Some(2);
                        if ok {
                            self.result.show_portrait = Some(dest);
                            ctrl.end_analysis();
                        } else {
                            ctrl.skip_call_preserve_esp();
                        }
                    }
                }
            }
        }
    }
}

pub(crate) fn analyze_show_portrait<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    show_portrait: E::VirtualAddress,
) -> ShowPortrait<'e> {
    let mut result = ShowPortrait {
        videos: None,
        talking_active: None,
        video_id: None,
    };

    let binary = actx.binary;
    let ctx = actx.ctx;

    let mut analyzer = ShowPortraitAnalyzer::<E> {
        result: &mut result,
        videos_candidate: None,
        video_id_candidate: None,
        state: ShowPortraitState::FlagCheck,
        arg_cache: &actx.arg_cache,
        check_show_talking_portrait_inline: true,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, show_portrait);
    analysis.analyze(&mut analyzer);

    result
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum ShowPortraitState {
    /// Follow arg2 != 0x52 branch
    FlagCheck,
    /// Find arg3 == 2 jump, follow it
    ArgJump,
    /// Should find if !videos { delete_videos; videos = null } block
    Videos,
    /// Should have x == video_id jump, then later on write something to video_id
    /// And video_id should be Mem8
    /// At the same time search for talking_active = 1 write
    /// May have to inline to show_talking_portrait(a1 = a2)
    VideoId,
}

struct ShowPortraitAnalyzer<'e, 'a, E: ExecutionState<'e>> {
    result: &'a mut ShowPortrait<'e>,
    videos_candidate: Option<&'e MemAccess<'e>>,
    video_id_candidate: Option<&'e MemAccess<'e>>,
    state: ShowPortraitState,
    arg_cache: &'a ArgCache<'e, E>,
    check_show_talking_portrait_inline: bool,
}

impl<'e, 'a, E: ExecutionState<'e>> scarf::Analyzer<'e> for ShowPortraitAnalyzer<'e, 'a, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        match self.state {
            ShowPortraitState::FlagCheck => {
                if let Operation::Jump { condition, to } = *op {
                    let condition = ctrl.resolve(condition);
                    let ok = condition.if_arithmetic_eq_neq()
                        .filter(|x| x.1.if_constant() == Some(0x52))
                        .map(|x| x.2);
                    if let Some(eq) = ok {
                        self.state = ShowPortraitState::ArgJump;
                        ctrl.clear_unchecked_branches();
                        ctrl.continue_at_neq_address(eq, to);
                    }
                } else if let Operation::Move(DestOperand::Memory(ref mem), value) = *op {
                    if mem.size == E::WORD_SIZE {
                        if ctrl.resolve(value) == ctx.const_0() {
                            // Videos object does have a branch where it is cleared before
                            // arg3 jump too, just ignore it and prevent it from making
                            // the memory location undef
                            ctrl.skip_operation();
                        }
                    }
                }
            }
            ShowPortraitState::ArgJump => {
                if let Operation::Jump { condition, to } = *op {
                    let condition = ctrl.resolve(condition);
                    let ok = condition.if_arithmetic_eq_neq()
                        .filter(|x| x.1.if_constant() == Some(2))
                        .filter(|x| {
                            ctx.and_const(x.0, 0xffff) ==
                                ctx.and_const(self.arg_cache.on_entry(2), 0xffff)
                        })
                        .map(|x| x.2);
                    if let Some(eq) = ok {
                        self.state = ShowPortraitState::Videos;
                        ctrl.clear_unchecked_branches();
                        ctrl.continue_at_eq_address(eq, to);
                    }
                }
            }
            ShowPortraitState::Videos => {
                if let Operation::Jump { condition, to } = *op {
                    let condition = ctrl.resolve(condition);
                    if let Some((op, eq)) = condition.if_arithmetic_eq_neq_zero(ctx) {
                        if let Some(mem) = ctrl.if_mem_word(op) {
                            self.videos_candidate = Some(mem);
                            ctrl.clear_unchecked_branches();
                            ctrl.continue_at_neq_address(eq, to);
                        }
                    }
                } else if let Operation::Move(DestOperand::Memory(ref mem), value) = *op {
                    if mem.size == E::WORD_SIZE {
                        if let Some(cand) = self.videos_candidate {
                            if ctrl.resolve(value) == ctx.const_0() &&
                                ctrl.resolve_mem(mem) == *cand
                            {
                                ctrl.skip_operation();
                                self.result.videos = Some(ctx.memory(cand));
                                self.state = ShowPortraitState::VideoId;
                            }
                        }
                    }
                }
            }
            ShowPortraitState::VideoId => {
                if let Operation::Jump { condition, .. } = *op {
                    self.check_show_talking_portrait_inline = false;
                    let condition = ctrl.resolve(condition);
                    if let Some((a, b, _)) = condition.if_arithmetic_eq_neq() {
                        if let Some((mem, _)) = Operand::either(a, b, |x| x.if_mem8()) {
                            self.video_id_candidate = Some(mem);
                        }
                    }
                } else if let Operation::Move(DestOperand::Memory(ref mem), value) = *op {
                    if let Some(cand) = self.video_id_candidate {
                        let mem = ctrl.resolve_mem(mem);
                        if mem.is_global() {
                            let value = ctrl.resolve(value);
                            if mem == *cand {
                                if value.if_constant().is_none() {
                                    single_result_assign(
                                        Some(ctx.memory(&mem)),
                                        &mut self.result.video_id,
                                    );
                                }
                            } else if value == ctx.const_1() {
                                single_result_assign(
                                    Some(ctx.memory(&mem)),
                                    &mut self.result.talking_active,
                                );
                            }
                            if self.result.video_id.is_some() &&
                                self.result.talking_active.is_some()
                            {
                                ctrl.end_analysis();
                            }
                        }
                    }
                } else if let Operation::Call(dest) = *op {
                    if self.check_show_talking_portrait_inline {
                        self.check_show_talking_portrait_inline = false;
                        let inline = ctrl.resolve_arg_u16(0) ==
                            ctx.and_const(self.arg_cache.on_entry(1), 0xffff);

                        if inline {
                            if let Some(dest) = ctrl.resolve_va(dest) {
                                ctrl.analyze_with_current_state(self, dest);
                                // talking_active is still at level 0, continue analysis
                            }
                        }
                    }
                }
            }
        }
    }
}

pub(crate) fn find_load_all_cursors<'acx, 'e, E: ExecutionState<'e>>(
    actx: &'acx AnalysisCtx<'e, E>,
    functions: &FunctionFinder<'_, 'e, E>,
) -> LoadAllCursors<E::VirtualAddress> {
    let mut result = LoadAllCursors {
        load_all_cursors: None,
        load_ddsgrp_cursor: None,
    };

    let binary = actx.binary;
    let ctx = actx.ctx;
    let str_refs = functions.string_refs(actx, b"cursor\\");
    let funcs = functions.functions();
    for str_ref in &str_refs {
        entry_of_until(binary, &funcs, str_ref.use_address, |entry| {
            let mut analyzer = LoadAllCursorsAnalyzer::<E> {
                entry,
                use_address: str_ref.use_address,
                result: &mut result,
                entry_of: EntryOf::Retry,
            };

            let mut analysis = FuncAnalysis::new(binary, ctx, entry);
            analysis.analyze(&mut analyzer);
            analyzer.entry_of
        });
        if result.load_all_cursors.is_some() {
            break;
        }
    }
    result
}

struct LoadAllCursorsAnalyzer<'e, 'a, E: ExecutionState<'e>> {
    entry: E::VirtualAddress,
    use_address: E::VirtualAddress,
    result: &'a mut LoadAllCursors<E::VirtualAddress>,
    entry_of: EntryOf<()>,
}

impl<'e, 'a, E: ExecutionState<'e>> scarf::Analyzer<'e> for LoadAllCursorsAnalyzer<'e, 'a, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if self.use_address.as_u64().wrapping_sub(ctrl.address().as_u64()) < 0x10 {
            self.entry_of = EntryOf::Stop;
        }
        if let Operation::Call(dest) = *op {
            let ok = if E::VirtualAddress::SIZE == 4 {
                ctrl.resolve_arg_u8(1).if_mem8().is_some() &&
                    ctrl.resolve_arg(2).if_mem32().is_some() &&
                    ctrl.resolve_arg(3).if_mem32().is_some() &&
                    ctrl.resolve_arg_u32(4).if_constant() == Some(0xa)
            } else {
                ctrl.resolve_arg_u8(1).if_mem8().is_some() &&
                    ctrl.resolve_arg(2).if_mem64().is_some() &&
                    ctrl.resolve_arg_u32(3).if_constant() == Some(0xa)
            };
            if ok && let Some(dest) = ctrl.resolve_va(dest) {
                self.result.load_all_cursors = Some(self.entry);
                self.result.load_ddsgrp_cursor = Some(dest);
                self.entry_of = EntryOf::Ok(());
                ctrl.end_analysis();
            }
        }
    }
}

pub(crate) fn cursor_scale_factor<'acx, 'e, E: ExecutionState<'e>>(
    actx: &'acx AnalysisCtx<'e, E>,
    load_all_cursors: E::VirtualAddress,
) -> Option<Operand<'e>> {
    let binary = actx.binary;
    let ctx = actx.ctx;

    let exec = E::initial_state(ctx, binary);
    let mut analysis = FuncAnalysis::with_state(binary, ctx, load_all_cursors, exec);
    let mut analyzer = CursorScaleFactorAnalyzer {
        result: None,
        state: CursorScaleFactorState::FindMax,
        phantom: std::marker::PhantomData,
    };
    analysis.analyze(&mut analyzer);
    analyzer.result
}

struct CursorScaleFactorAnalyzer<'e, E: ExecutionState<'e>> {
    result: Option<Operand<'e>>,
    state: CursorScaleFactorState,
    phantom: std::marker::PhantomData<E>,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum CursorScaleFactorState {
    FindMax,
    FindStore,
}

impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for CursorScaleFactorAnalyzer<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;

    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        let binary = ctrl.binary();

        match self.state {
            // Look for a max(value, 0.25f)
            CursorScaleFactorState::FindMax => {
                if let Operation::ConditionalMove(ref dest, src, cond) = *op {
                    let condition = ctrl.resolve(cond);
                    if condition.if_arithmetic_float(ArithOpType::GreaterThan).is_none() {
                        return;
                    }

                    let r = ctrl.resolve(src);
                    let Some(constant) = r.if_constant_or_read_binary(binary) else {
                        return;
                    };

                    // 0.25f
                    if constant == 0x3e800000 {
                        ctrl.skip_operation();
                        ctrl.move_unresolved(dest, ctx.custom(0));
                        self.state = CursorScaleFactorState::FindStore;
                    }
                }
            }
            // Look for storing that result in a global memory location
            CursorScaleFactorState::FindStore => {
                if let Operation::Move(DestOperand::Memory(ref mem), value) = *op
                    && mem.size == MemAccessSize::Mem32
                {
                    let result = ctrl.resolve_mem(mem);
                    let value = ctrl.resolve(value);

                    if value.unwrap_and_mask().if_custom() == Some(0) && result.is_global() {
                        self.result = Some(ctx.memory(&result));
                        ctrl.end_analysis();
                    }
                }
            }
        }
    }
}

pub(crate) fn cursor_dimension_patch<'acx, 'e, E: ExecutionState<'e>>(
    actx: &'acx AnalysisCtx<'e, E>,
    load_ddsgrp_cursor: E::VirtualAddress,
) -> Option<Patch<E::VirtualAddress>> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    // This function has a large branch depending on arg1 bool, the patch point
    // is after that so make sure to walk through just one branch to save bit of time.
    // (Both branches of if/else are big though)
    let mut exec = E::initial_state(ctx, binary);
    exec.move_resolved(
        &DestOperand::from_oper(actx.arg_cache.on_entry(1)),
        ctx.constant(0),
    );
    let mut analysis = FuncAnalysis::with_state(binary, ctx, load_ddsgrp_cursor, exec);
    let mut analyzer = CursorDimensionPatchAnalyzer {
        result: None,
        state: CursorDimensionPatchState::Patch,
    };
    analysis.analyze(&mut analyzer);
    analyzer.result
}

struct CursorDimensionPatchAnalyzer<'e, E: ExecutionState<'e>> {
    result: Option<Patch<E::VirtualAddress>>,
    state: CursorDimensionPatchState,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum CursorDimensionPatchState {
    /// Find jump `41 > x`, patch it to always jump.
    Patch,
}

impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for CursorDimensionPatchAnalyzer<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match self.state {
            CursorDimensionPatchState::Patch => {
                if let Operation::Jump { condition, .. } = *op {
                    let binary = ctrl.binary();
                    let condition = ctrl.resolve(condition);
                    let mut ok = condition.if_arithmetic_gt()
                        .is_some_and(|(l, _)| l.if_constant() == Some(0x41));
                    if !ok {
                        // Some old versions used float comparison which is lot messier to unpack:
                        // or of 3 checks, one of which is f32 cmp (Mem32[x] > _) where
                        // x is rdata address to constant 64.0
                        let check_f32_cmp = |op: Operand<'_>| {
                            if let Some((l, _)) =
                                    op.if_arithmetic_float(ArithOpType::GreaterThan) &&
                                let Some(mem) = l.if_mem32() &&
                                let Some(addr) = mem.if_constant_address() &&
                                let Ok(value) =
                                    binary.read_u32(E::VirtualAddress::from_u64(addr)) &&
                                value == 0x4280_0000
                            {
                                true
                            } else {
                                false
                            }
                        };
                        let mut op = condition;
                        while let Some((l, r)) = op.if_arithmetic_or() {
                            if check_f32_cmp(r) {
                                ok = true;
                                break;
                            }
                            op = l;
                        }
                        if !ok {
                            ok = check_f32_cmp(op);
                        }
                    }
                    if ok {
                        let address = ctrl.address();
                        if let Some(patch) = make_jump_unconditional(binary, address) {
                            self.result = Some(Patch {
                                address,
                                data: Vec::from(&patch[..]),
                            });
                        }
                        ctrl.end_analysis();
                    }
                } else if let Operation::Move(DestOperand::Memory(ref mem), value) = *op {
                    // Ignore moves of 0 to stack variables as that's sometimes used in vec
                    // init, and then that vec size is changed in a function we don't see to
                    // and we don't reach correct point in analysis due to that.
                    let value = ctrl.resolve(value);
                    let ctx = ctrl.ctx();
                    if value == ctx.const_0() {
                        let mem = ctrl.resolve_mem(mem);
                        if is_stack_memory::<E::VirtualAddress>(&mem, ctx) {
                            ctrl.skip_operation();
                            ctrl.write_memory(&mem, ctx.new_undef());
                        }
                    }
                }
            }
        }
    }
}

fn is_stack_memory<'e, Va: VirtualAddress>(mem: &MemAccess<'e>, ctx: OperandCtx<'e>) -> bool {
    let base = mem.address().0;
    if base == ctx.register(4) {
        true
    } else if Va::SIZE == 4 {
        // May be stack pointer which was aligned to 16 bytes
        // (rsp - x) & ffff_fff8 or such
        if let Some((l, r)) = base.if_and_with_const() &&
            r & 0xffff_fff0 == 0xffff_fff0 &&
            let Some((l, _)) = l.if_sub_with_const() &&
            l == ctx.register(4)
        {
            true
        } else {
            false
        }
    } else {
        false
    }
}

pub(crate) struct RclickFeedback<Va: VirtualAddress> {
    pub show_cursor_marker_at: Option<Va>,
    pub set_sprite_selection_flash_timer: Option<Va>,
}

pub(crate) fn rclick_feedback<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    game_screen_rclick: E::VirtualAddress,
    draw_cursor_marker: Operand<'e>,
) -> RclickFeedback<E::VirtualAddress> {
    // game_screen_rclick shows feedback for where the click landed:
    //  if fow_sprite != null {
    //      set_sprite_selection_flash_timer(fow_sprite, 0x1f);
    //  } else if unit == null {
    //      show_cursor_marker_at(x, y);
    //  } else {
    //      set_sprite_selection_flash_timer(unit, 0x1f);
    //  }
    // The flash function is recognized from the 0x1f argument and storing its second argument
    // to arg1.sprite.selection_flash_timer, show_cursor_marker_at from storing 1 to
    // draw_cursor_marker.
    // Builds before 1.21.2 do this in a helper function called by game_screen_rclick,
    // with the flash timer writes inlined, so show_cursor_marker_at is searched one call
    // deeper if game_screen_rclick doesn't call it directly.
    let bump = &actx.bump;
    let mut result = RclickFeedback {
        show_cursor_marker_at: None,
        set_sprite_selection_flash_timer: None,
    };
    let callees = collect_callees(actx, game_screen_rclick, Some(&mut result));
    let flash = result.set_sprite_selection_flash_timer;
    result.show_cursor_marker_at = callees.iter()
        .copied()
        .filter(|&f| Some(f) != flash)
        .find(|&f| does_show_cursor_marker(actx, f, draw_cursor_marker));
    if result.show_cursor_marker_at.is_none() {
        let mut checked = BumpVec::from_iter_in(callees.iter().copied(), bump);
        'outer: for &func in callees.iter() {
            if Some(func) == flash {
                continue;
            }
            for inner in collect_callees(actx, func, None) {
                if checked.contains(&inner) {
                    continue;
                }
                checked.push(inner);
                if does_show_cursor_marker(actx, inner, draw_cursor_marker) {
                    result.show_cursor_marker_at = Some(inner);
                    break 'outer;
                }
            }
        }
    }
    result
}

/// Returns functions that `func` calls, without duplicates. If `flash` is set, also checks
/// calls with a 0x1f timer argument for set_sprite_selection_flash_timer.
fn collect_callees<'acx, 'e, E: ExecutionState<'e>>(
    actx: &'acx AnalysisCtx<'e, E>,
    func: E::VirtualAddress,
    flash: Option<&mut RclickFeedback<E::VirtualAddress>>,
) -> BumpVec<'acx, E::VirtualAddress> {
    struct Analyzer<'a, 'acx, 'e, E: ExecutionState<'e>> {
        flash: Option<&'a mut RclickFeedback<E::VirtualAddress>>,
        actx: &'acx AnalysisCtx<'e, E>,
        callees: BumpVec<'acx, E::VirtualAddress>,
    }

    impl<'a, 'acx, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for Analyzer<'a, 'acx, 'e, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
            if let Operation::Call(dest) = *op {
                let Some(dest) = ctrl.resolve_va(dest) else { return };
                if self.callees.contains(&dest) {
                    return;
                }
                self.callees.push(dest);
                if let Some(ref mut result) = self.flash {
                    // Thiscall on 32-bit, but accept a stack-passed `this` too.
                    let is_flash_call = result.set_sprite_selection_flash_timer.is_none() &&
                        (ctrl.resolve_arg_thiscall_u8(0).if_constant() == Some(0x1f) ||
                            ctrl.resolve_arg_u8(1).if_constant() == Some(0x1f));
                    if is_flash_call && is_set_sprite_selection_flash_timer(self.actx, dest) {
                        result.set_sprite_selection_flash_timer = Some(dest);
                    }
                }
            }
        }
    }

    let mut analyzer = Analyzer::<E> {
        flash,
        actx,
        callees: bumpvec_with_capacity(0x20, &actx.bump),
    };
    let mut analysis = FuncAnalysis::new(actx.binary, actx.ctx, func);
    analysis.analyze(&mut analyzer);
    analyzer.callees
}

/// Checks that `func` stores its u8 timer argument to `arg1.sprite.selection_flash_timer`.
/// `arg1` may be passed as `this` or as the first stack argument.
fn is_set_sprite_selection_flash_timer<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    func: E::VirtualAddress,
) -> bool {
    struct Analyzer<'a, 'e, E: ExecutionState<'e>> {
        result: bool,
        arg_cache: &'a ArgCache<'e, E>,
    }

    impl<'a, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for Analyzer<'a, 'e, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
            if let Operation::Move(DestOperand::Memory(ref mem), value) = *op {
                if mem.size != MemAccessSize::Mem8 {
                    return;
                }
                let ctx = ctrl.ctx();
                let dest = ctrl.resolve_mem(mem);
                let layouts = E::struct_layouts();
                let Some(sprite) = dest.if_offset(layouts.sprite_selection_flash_timer())
                    else { return };
                let Some(this) = layouts.if_unit_sprite(sprite) else { return };
                let value = ctx.and_const(ctrl.resolve(value), 0xff);
                let ok = if this == ctx.register(1) {
                    value == ctx.and_const(self.arg_cache.on_thiscall_entry(0), 0xff)
                } else if this == self.arg_cache.on_entry(0) {
                    value == ctx.and_const(self.arg_cache.on_entry(1), 0xff)
                } else {
                    false
                };
                if ok {
                    self.result = true;
                    ctrl.end_analysis();
                }
            }
        }
    }

    let mut analyzer = Analyzer::<E> {
        result: false,
        arg_cache: &actx.arg_cache,
    };
    let mut analysis = FuncAnalysis::new(actx.binary, actx.ctx, func);
    analysis.analyze(&mut analyzer);
    analyzer.result
}

/// Checks that `func` stores 1 to `draw_cursor_marker`.
fn does_show_cursor_marker<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    func: E::VirtualAddress,
    draw_cursor_marker: Operand<'e>,
) -> bool {
    struct Analyzer<'e, E: ExecutionState<'e>> {
        result: bool,
        draw_cursor_marker: Operand<'e>,
        phantom: std::marker::PhantomData<E>,
    }

    impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for Analyzer<'e, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
            if let Operation::Move(DestOperand::Memory(ref mem), value) = *op {
                if mem.size != MemAccessSize::Mem8 {
                    return;
                }
                if ctrl.resolve(value).if_constant() != Some(1) {
                    return;
                }
                let dest = ctrl.resolve_mem(mem);
                if ctrl.ctx().memory(&dest) == self.draw_cursor_marker {
                    self.result = true;
                    ctrl.end_analysis();
                }
            }
        }
    }

    let mut analyzer = Analyzer::<E> {
        result: false,
        draw_cursor_marker,
        phantom: Default::default(),
    };
    let mut analysis = FuncAnalysis::new(actx.binary, actx.ctx, func);
    analysis.analyze(&mut analyzer);
    analyzer.result
}

pub(crate) struct FollowUnit<'e, Va: VirtualAddress> {
    pub set_follow_unit: Option<Va>,
    pub follow_view_active: Option<Operand<'e>>,
    pub follow_unit_unique_id: Option<Operand<'e>>,
}

pub(crate) fn analyze_follow_unit<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    game_screen_rclick: E::VirtualAddress,
    find_unit_for_click: E::VirtualAddress,
    move_screen: E::VirtualAddress,
) -> FollowUnit<'e, E::VirtualAddress> {
    // When a replay viewer or observer right clicks, game_screen_rclick does
    //  if is_replay_or_observer() {
    //      mouse_event_to_map_point(&pos, event);
    //      set_follow_unit(find_unit_for_click(pos.x, pos.y), 1);
    //      return;
    //  }
    // and set_follow_unit(unit, toggle) is
    //  id = unit_unique_id(unit);
    //  already = follow_view_active && id == follow_unit_unique_id;
    //  if id == 0 || (toggle != 0 && already) {
    //      follow_view_active = 0;
    //      follow_unit_unique_id = 0;
    //  } else {
    //      follow_view_active = 1;
    //      follow_unit_unique_id = id;
    //  }
    // follow_view_active is also set when following a player's view, and move_screen does
    // nothing while it is set:
    //  if !is_smooth_screen_scroll_active() && !is_follow_player_view_active(0) {
    //      set_screen_position(x, y);
    //  }
    // with is_follow_player_view_active checking follow_view_active.
    //
    // So set_follow_unit is the function called with (find_unit_for_click(..), 1) that
    // stores both 1 and 0 to a byte that move_screen (or a function it calls) checks,
    // and both a computed value and 0 to a single u32 global.
    let mut result = FollowUnit {
        set_follow_unit: None,
        follow_view_active: None,
        follow_unit_unique_id: None,
    };
    let bump = &actx.bump;
    let mut analyzer = FollowUnitCallAnalyzer::<E> {
        find_unit_for_click,
        candidates: bumpvec_with_capacity(0x4, bump),
    };
    let mut analysis = FuncAnalysis::new(actx.binary, actx.ctx, game_screen_rclick);
    analysis.analyze(&mut analyzer);
    if analyzer.candidates.is_empty() {
        return result;
    }
    let move_screen_bytes = byte_globals_checked_by(actx, move_screen);
    for (i, &func) in analyzer.candidates.iter().enumerate() {
        if analyzer.candidates[..i].contains(&func) {
            continue;
        }
        let stores = follow_unit_stores(actx, func);
        let flag = stores.flag_set.iter()
            .copied()
            .find(|&x| stores.flag_cleared.contains(&x) && move_screen_bytes.contains(&x));
        let Some(flag) = flag else { continue };
        let mut ids = stores.id_set.iter()
            .copied()
            .filter(|&x| stores.id_cleared.contains(&x));
        let (Some(id), None) = (ids.next(), ids.next()) else { continue };
        result.set_follow_unit = Some(func);
        result.follow_view_active = Some(flag);
        result.follow_unit_unique_id = Some(id);
        break;
    }
    result
}

/// Returns Mem8 globals that `func`, or a function it calls, compares in a jump condition.
fn byte_globals_checked_by<'acx, 'e, E: ExecutionState<'e>>(
    actx: &'acx AnalysisCtx<'e, E>,
    func: E::VirtualAddress,
) -> BumpVec<'acx, Operand<'e>> {
    struct Analyzer<'acx, 'e, E: ExecutionState<'e>> {
        result: BumpVec<'acx, Operand<'e>>,
        inline_depth: u8,
        phantom: std::marker::PhantomData<E>,
    }

    impl<'acx, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for Analyzer<'acx, 'e, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
            match *op {
                Operation::Call(dest) => {
                    if self.inline_depth == 0 {
                        if let Some(dest) = ctrl.resolve_va(dest) {
                            self.inline_depth = 1;
                            ctrl.analyze_with_current_state(self, dest);
                            self.inline_depth = 0;
                        }
                    }
                }
                Operation::Jump { condition, .. } => {
                    let condition = ctrl.resolve(condition);
                    for part in condition.iter_no_mem_addr() {
                        let is_global_byte = part.if_memory()
                            .is_some_and(|x| x.size == MemAccessSize::Mem8 && x.is_global());
                        if is_global_byte && !self.result.contains(&part) {
                            self.result.push(part);
                        }
                    }
                }
                _ => (),
            }
        }
    }

    let mut analyzer = Analyzer::<E> {
        result: bumpvec_with_capacity(0x8, &actx.bump),
        inline_depth: 0,
        phantom: Default::default(),
    };
    let mut analysis = FuncAnalysis::new(actx.binary, actx.ctx, func);
    analysis.analyze(&mut analyzer);
    analyzer.result
}

struct FollowUnitCallAnalyzer<'acx, 'e, E: ExecutionState<'e>> {
    find_unit_for_click: E::VirtualAddress,
    /// Functions called with (find_unit_for_click(..), 1).
    candidates: BumpVec<'acx, E::VirtualAddress>,
}

impl<'acx, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    FollowUnitCallAnalyzer<'acx, 'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Call(dest) = *op {
            let Some(dest) = ctrl.resolve_va(dest) else { return };
            if dest == self.find_unit_for_click {
                ctrl.do_call_with_result(ctrl.ctx().custom(0));
                return;
            }
            let is_candidate = ctrl.resolve_arg(0).unwrap_and_mask().if_custom() == Some(0) &&
                ctrl.resolve_arg_u8(1).if_constant() == Some(1);
            if is_candidate {
                self.candidates.push(dest);
            }
        }
    }
}

/// Globals that a function stores to, without duplicates.
struct FollowUnitStores<'acx, 'e> {
    /// Mem8 globals assigned 1.
    flag_set: BumpVec<'acx, Operand<'e>>,
    /// Mem8 globals assigned 0.
    flag_cleared: BumpVec<'acx, Operand<'e>>,
    /// Mem32 globals assigned a non-constant value.
    id_set: BumpVec<'acx, Operand<'e>>,
    /// Mem32 globals assigned 0.
    id_cleared: BumpVec<'acx, Operand<'e>>,
}

fn follow_unit_stores<'acx, 'e, E: ExecutionState<'e>>(
    actx: &'acx AnalysisCtx<'e, E>,
    func: E::VirtualAddress,
) -> FollowUnitStores<'acx, 'e> {
    struct Analyzer<'acx, 'e, E: ExecutionState<'e>> {
        result: FollowUnitStores<'acx, 'e>,
        phantom: std::marker::PhantomData<E>,
    }

    impl<'acx, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for Analyzer<'acx, 'e, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
            if let Operation::Move(DestOperand::Memory(ref mem), value) = *op {
                let dest = ctrl.resolve_mem(mem);
                if !dest.is_global() || dest.if_constant_address().is_none() {
                    return;
                }
                let value = ctrl.resolve(value);
                let list = match (dest.size, value.if_constant()) {
                    (MemAccessSize::Mem8, Some(1)) => &mut self.result.flag_set,
                    (MemAccessSize::Mem8, Some(0)) => &mut self.result.flag_cleared,
                    (MemAccessSize::Mem32, Some(0)) => &mut self.result.id_cleared,
                    (MemAccessSize::Mem32, None) => &mut self.result.id_set,
                    _ => return,
                };
                let dest = ctrl.ctx().memory(&dest);
                if !list.contains(&dest) {
                    list.push(dest);
                }
            }
        }
    }

    let bump = &actx.bump;
    let mut analyzer = Analyzer::<E> {
        result: FollowUnitStores {
            flag_set: bumpvec_with_capacity(0x4, bump),
            flag_cleared: bumpvec_with_capacity(0x4, bump),
            id_set: bumpvec_with_capacity(0x4, bump),
            id_cleared: bumpvec_with_capacity(0x4, bump),
        },
        phantom: Default::default(),
    };
    let mut analysis = FuncAnalysis::new(actx.binary, actx.ctx, func);
    analysis.analyze(&mut analyzer);
    analyzer.result
}

pub(crate) fn activate_selection_hotkey<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    functions: &FunctionFinder<'_, 'e, E>,
    select_units: E::VirtualAddress,
) -> Option<E::VirtualAddress> {
    // activate_selection_hotkey(group) is
    //  if is_local_observer() {
    //      return;
    //  }
    //  for id in game.selection_hotkeys[local_unique_player_id][group] until 0 {
    //      unit = unit_from_unique_id(id);
    //      if unit is visible, owned by command_user and can be group selected {
    //          units[amount++] = unit;
    //      }
    //  }
    //  if amount != 0 {
    //      cancel_targeting_and_building_placement();
    //      select_units(amount, units, 1, 0);
    //      send_selection_hotkey_command(1, group, units, amount);
    //  }
    // where send_selection_hotkey_command(op, group, ..) sends the hotkey command
    // {0x13, op, group}. Op 1 is recall and is sent only from here; assigning to or adding
    // to a group sends op 0 / 2 with constant groups and without selecting units.
    //
    // So the function is the select_units caller whose next call after select_units
    // gets 1 and the function's own first argument as its first two arguments.
    let binary = actx.binary;
    let ctx = actx.ctx;
    let group = ctx.and_const(actx.arg_cache.on_entry(0), 0xff);
    let callers = functions.find_callers(actx, select_units);
    let funcs = functions.functions();
    let mut result = None;
    for caller in callers {
        let new = entry_of_until(binary, &funcs, caller, |entry| {
            let mut analyzer = ActivateSelectionHotkeyAnalyzer::<E> {
                entry_of: EntryOf::Retry,
                select_units,
                call_address: caller,
                group,
                after_select_units: false,
            };
            let mut analysis = FuncAnalysis::new(binary, ctx, entry);
            analysis.analyze(&mut analyzer);
            analyzer.entry_of
        });
        if let EntryOfResult::Ok(entry, ()) = new {
            single_result_assign(Some(entry), &mut result);
        }
    }
    result
}

struct ActivateSelectionHotkeyAnalyzer<'e, E: ExecutionState<'e>> {
    entry_of: EntryOf<()>,
    select_units: E::VirtualAddress,
    call_address: E::VirtualAddress,
    /// First argument of the analyzed function as u8.
    group: Operand<'e>,
    after_select_units: bool,
}

impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for ActivateSelectionHotkeyAnalyzer<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Call(dest) = *op {
            if self.after_select_units {
                self.after_select_units = false;
                let is_recall = ctrl.resolve_arg_u8(0).if_constant() == Some(1) &&
                    ctrl.resolve_arg_u8(1) == self.group;
                if is_recall {
                    self.entry_of = EntryOf::Ok(());
                    ctrl.end_analysis();
                }
                return;
            }
            if ctrl.instruction_contains_address(self.call_address) &&
                ctrl.resolve_va(dest) == Some(self.select_units)
            {
                self.entry_of = EntryOf::Stop;
                self.after_select_units = true;
            }
        }
    }
}

pub(crate) fn center_and_activate_selection_hotkey<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    functions: &FunctionFinder<'_, 'e, E>,
    move_screen: E::VirtualAddress,
    activate_selection_hotkey: E::VirtualAddress,
) -> Option<E::VirtualAddress> {
    // center_and_activate_selection_hotkey(group) is
    //  center_view_on_selection_hotkey(group);
    //  activate_selection_hotkey(group);
    // where center_view_on_selection_hotkey moves the screen with move_screen to the
    // average position of the group's units, and may be inlined.
    // The other activate_selection_hotkey callers (the UI hotkey switch with constant
    // groups, recalling a selection history group) don't move the screen, and the other
    // center_view_on_selection_hotkey caller (send_selection_hotkey_command, centering
    // on a double press) doesn't call activate_selection_hotkey.
    //
    // So the function is the one that calls move_screen, or calls a function that calls
    // move_screen with its own first argument, and also calls or tail calls
    // activate_selection_hotkey with its own first argument.
    let binary = actx.binary;
    let ctx = actx.ctx;
    let funcs = functions.functions();
    let group = ctx.and_const(actx.arg_cache.on_entry(0), 0xff);
    let mut centering_funcs = bumpvec_with_capacity(0x10, &actx.bump);
    let mut result = None;
    let check = |call_address: E::VirtualAddress, centering_funcs: &[E::VirtualAddress]| {
        entry_of_until(binary, &funcs, call_address, |entry| {
            let mut analyzer = CenterAndActivateSelectionHotkeyAnalyzer::<E> {
                entry_of: EntryOf::Retry,
                call_address,
                move_screen,
                activate_selection_hotkey,
                centering_funcs,
                group,
                entry_esp: ctx.register(4),
                arg_cache: &actx.arg_cache,
                centers: false,
                activates: false,
            };
            let mut analysis = FuncAnalysis::new(binary, ctx, entry);
            analysis.analyze(&mut analyzer);
            if analyzer.centers && analyzer.activates {
                EntryOf::Ok(())
            } else {
                analyzer.entry_of
            }
        })
    };
    // Functions calling move_screen directly; matches if centering was inlined.
    for caller in functions.find_callers(actx, move_screen) {
        match check(caller, &[]) {
            EntryOfResult::Ok(entry, ()) => {
                single_result_assign(Some(entry), &mut result);
            }
            EntryOfResult::Entry(entry) => {
                if !centering_funcs.contains(&entry) {
                    centering_funcs.push(entry);
                }
            }
            EntryOfResult::None => (),
        }
    }
    // Functions calling one of those.
    for &func in centering_funcs.iter() {
        for caller in functions.find_callers(actx, func) {
            if let EntryOfResult::Ok(entry, ()) = check(caller, &centering_funcs) {
                single_result_assign(Some(entry), &mut result);
            }
        }
    }
    result
}

struct CenterAndActivateSelectionHotkeyAnalyzer<'a, 'e, E: ExecutionState<'e>> {
    entry_of: EntryOf<()>,
    call_address: E::VirtualAddress,
    move_screen: E::VirtualAddress,
    activate_selection_hotkey: E::VirtualAddress,
    /// Functions that call move_screen.
    centering_funcs: &'a [E::VirtualAddress],
    /// First argument of the analyzed function as u8.
    group: Operand<'e>,
    entry_esp: Operand<'e>,
    arg_cache: &'a ArgCache<'e, E>,
    centers: bool,
    activates: bool,
}

impl<'a, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    CenterAndActivateSelectionHotkeyAnalyzer<'a, 'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let Some((dest, is_tail)) = ctrl.call_or_tail_call(op, self.entry_esp) else {
            return;
        };
        if ctrl.instruction_contains_address(self.call_address) {
            self.entry_of = EntryOf::Stop;
        }
        let ctx = ctrl.ctx();
        let arg = if is_tail {
            ctrl.resolve(self.arg_cache.on_entry(0))
        } else {
            ctrl.resolve_arg(0)
        };
        let is_same_group = ctx.and_const(arg, 0xff) == self.group;
        if dest == self.move_screen {
            self.centers = true;
        } else if is_same_group {
            if dest == self.activate_selection_hotkey {
                self.activates = true;
            } else if self.centering_funcs.contains(&dest) {
                self.centers = true;
            }
        }
        if is_tail {
            ctrl.end_branch();
        } else {
            // Keeps esp known after the call so that a tail call to
            // activate_selection_hotkey after it is recognized.
            ctrl.skip_call_preserve_esp();
        }
    }
}

pub(crate) struct BuildingPlacementPreview<'e, Va: VirtualAddress> {
    pub update_building_placement_preview: Option<Va>,
    pub x_tile: Option<Operand<'e>>,
    pub y_tile: Option<Operand<'e>>,
    pub unit_ids: Option<Operand<'e>>,
    pub has_parent: Option<Operand<'e>>,
    pub error: Option<Operand<'e>>,
}

pub(crate) fn analyze_building_placement_preview<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    building_placement_lclick: E::VirtualAddress,
    update_building_placement_state: E::VirtualAddress,
    is_placing_building: Operand<'e>,
) -> BuildingPlacementPreview<'e, E::VirtualAddress> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let mut result = BuildingPlacementPreview {
        update_building_placement_preview: None,
        x_tile: None,
        y_tile: None,
        unit_ids: None,
        has_parent: None,
        error: None,
    };
    let mut analyzer = BuildingPlacementPreviewAnalyzer::<E> {
        result: &mut result,
        update_building_placement_state,
        is_placing_building,
        state: BuildingPlacementPreviewState::PlacedBuildingCall,
        inline_depth: 0,
        inline_entry: E::VirtualAddress::from_u64(0),
        is_placing_building_checked: false,
        mem16_stores: bumpvec_with_capacity(0x10, &actx.bump),
        mem16_store_depth: 0,
        unit_id: None,
        has_parent_candidate: None,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, building_placement_lclick);
    analysis.analyze(&mut analyzer);
    result
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum BuildingPlacementPreviewState {
    /// Find update_building_placement_state(_, _, x_tile, y_tile, unit_ids[1], 1, 1, 0, 0),
    /// with x_tile and y_tile having been stored to u16 globals before the call.
    /// Inlines the functions that building_placement_lclick calls; the preview function
    /// returns early if is_placing_building == 0. Callees of the preview function are
    /// inlined too, as some builds store the tile and call update_building_placement_state
    /// in separate helper functions.
    PlacedBuildingCall,
    /// After the first call, `if has_parent != 0` leads to
    /// update_building_placement_state(_, _, _, _, unit_ids[0], 0, 1, 0, 0),
    /// and the result of the first call is stored to a u32 global.
    ParentCall,
}

struct BuildingPlacementPreviewAnalyzer<'a, 'acx, 'e, E: ExecutionState<'e>> {
    result: &'a mut BuildingPlacementPreview<'e, E::VirtualAddress>,
    update_building_placement_state: E::VirtualAddress,
    is_placing_building: Operand<'e>,
    state: BuildingPlacementPreviewState,
    inline_depth: u8,
    /// Entry of the function inlined from building_placement_lclick.
    inline_entry: E::VirtualAddress,
    is_placing_building_checked: bool,
    /// Constant addresses of Mem16 globals written so far.
    mem16_stores: BumpVec<'acx, u64>,
    /// Inline depth of the function that wrote to `mem16_stores` last.
    mem16_store_depth: u8,
    /// Mem16[unit_ids + 2]
    unit_id: Option<MemAccess<'e>>,
    has_parent_candidate: Option<Operand<'e>>,
}

impl<'a, 'acx, 'e, E: ExecutionState<'e>> BuildingPlacementPreviewAnalyzer<'a, 'acx, 'e, E> {
    /// Returns the stored Mem16 global that holds the same value as the call argument.
    fn stored_mem16_arg(
        &self,
        ctrl: &mut Control<'e, '_, '_, Self>,
        arg_index: u8,
    ) -> Option<Operand<'e>> {
        let ctx = ctrl.ctx();
        let arg = ctrl.resolve_arg_u16(arg_index);
        if arg.if_constant().is_some() {
            return None;
        }
        self.mem16_stores.iter()
            .map(|&addr| ctx.mem16c(addr))
            .find(|&mem| ctrl.resolve(mem) == arg)
    }

    fn set_call_result(&self, ctrl: &mut Control<'e, '_, '_, Self>) {
        // Both calls get the same result, so that the value that is stored to the
        // error global stays Custom(0) when branches merge.
        let ctx = ctrl.ctx();
        ctrl.skip_call_preserve_esp();
        ctrl.set_register(0, ctx.custom(0));
    }
}

impl<'a, 'acx, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    BuildingPlacementPreviewAnalyzer<'a, 'acx, 'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        match *op {
            Operation::Call(dest) => {
                let Some(dest) = ctrl.resolve_va(dest) else { return };
                if dest != self.update_building_placement_state {
                    let inline = self.state == BuildingPlacementPreviewState::PlacedBuildingCall &&
                        (self.inline_depth == 0 ||
                            (self.inline_depth == 1 && self.is_placing_building_checked));
                    if inline {
                        if self.inline_depth == 0 {
                            self.inline_entry = dest;
                            self.is_placing_building_checked = false;
                            self.mem16_stores.clear();
                            self.inline_depth = 1;
                            ctrl.analyze_with_current_state(self, dest);
                            self.inline_depth = 0;
                            if self.state != BuildingPlacementPreviewState::PlacedBuildingCall {
                                ctrl.end_analysis();
                            }
                        } else {
                            // Continue with the state at the helper function's return, so
                            // that an update_building_placement_state result that the helper
                            // returns reaches the error store.
                            self.inline_depth = 2;
                            ctrl.inline(self, dest);
                            ctrl.skip_operation();
                            self.inline_depth = 1;
                        }
                    }
                    return;
                }
                let layer = ctrl.resolve_arg_u32(5).if_constant();
                let ok = ctrl.resolve_arg_u8(6) == ctx.const_1() &&
                    ctrl.resolve_arg_u8(7) == ctx.const_0() &&
                    ctrl.resolve_arg_u8(8) == ctx.const_0();
                if !ok {
                    return;
                }
                let unit_id = ctrl.resolve_arg_u16(4)
                    .if_mem16()
                    .filter(|x| x.if_constant_address().is_some());
                let Some(&unit_id) = unit_id else { return };
                match self.state {
                    BuildingPlacementPreviewState::PlacedBuildingCall => {
                        if layer != Some(1) {
                            return;
                        }
                        let x_tile = self.stored_mem16_arg(ctrl, 2);
                        let y_tile = self.stored_mem16_arg(ctrl, 3);
                        if let (Some(x_tile), Some(y_tile)) = (x_tile, y_tile) {
                            if x_tile != y_tile {
                                self.result.x_tile = Some(x_tile);
                                self.result.y_tile = Some(y_tile);
                                self.unit_id = Some(unit_id);
                                if self.inline_depth != 0 && self.is_placing_building_checked {
                                    self.result.update_building_placement_preview =
                                        Some(self.inline_entry);
                                }
                                self.state = BuildingPlacementPreviewState::ParentCall;
                                ctrl.clear_unchecked_branches();
                                self.set_call_result(ctrl);
                            }
                        }
                    }
                    BuildingPlacementPreviewState::ParentCall => {
                        if layer != Some(0) {
                            return;
                        }
                        let placed_unit_id = self.unit_id
                            .and_then(|x| x.if_constant_address());
                        let parent_unit_id = unit_id.if_constant_address();
                        if let (Some(placed), Some(parent)) = (placed_unit_id, parent_unit_id) {
                            if parent.wrapping_add(2) == placed {
                                self.result.unit_ids = Some(ctx.constant(parent));
                                self.result.has_parent = self.has_parent_candidate;
                            }
                        }
                        self.set_call_result(ctrl);
                        if self.result.unit_ids.is_some() && self.result.error.is_some() {
                            ctrl.end_analysis();
                        }
                    }
                }
            }
            Operation::Move(DestOperand::Memory(ref mem), value) => {
                if mem.size == MemAccessSize::Mem16 {
                    if self.state == BuildingPlacementPreviewState::PlacedBuildingCall {
                        let mem = ctrl.resolve_mem(mem);
                        if let Some(addr) = mem.if_constant_address() {
                            if !self.mem16_stores.contains(&addr) {
                                self.mem16_stores.push(addr);
                            }
                            self.mem16_store_depth = self.inline_depth;
                        }
                    }
                } else if mem.size == MemAccessSize::Mem32 {
                    if self.state == BuildingPlacementPreviewState::ParentCall &&
                        self.result.error.is_none()
                    {
                        let value = ctrl.resolve(value);
                        if value.unwrap_and_mask() == ctx.custom(0) {
                            let mem = ctrl.resolve_mem(mem);
                            if mem.is_global() {
                                self.result.error = Some(ctx.memory(&mem));
                                if self.result.unit_ids.is_some() {
                                    ctrl.end_analysis();
                                }
                            }
                        }
                    }
                }
            }
            Operation::Jump { condition, .. } => {
                let condition = ctrl.resolve(condition);
                let after_tile_stores = self.inline_depth != 0 &&
                    self.state == BuildingPlacementPreviewState::PlacedBuildingCall &&
                    self.mem16_stores.len() >= 2 &&
                    self.mem16_store_depth == self.inline_depth;
                if after_tile_stores && condition.if_constant().is_none() {
                    // The tile is moved by one if the tile's screen position is negative.
                    // Follow only one branch, so that the merged x/y tile values don't become
                    // undefined before they are passed to update_building_placement_state.
                    ctrl.skip_operation();
                    return;
                }
                let Some((x, _)) = condition.if_arithmetic_eq_neq_zero(ctx) else { return };
                match self.state {
                    BuildingPlacementPreviewState::PlacedBuildingCall => {
                        if self.inline_depth != 0 && x == self.is_placing_building {
                            self.is_placing_building_checked = true;
                        }
                    }
                    BuildingPlacementPreviewState::ParentCall => {
                        if self.has_parent_candidate.is_none() {
                            let is_global_u32 = x.if_mem32()
                                .is_some_and(|x| x.if_constant_address().is_some());
                            if is_global_u32 && x != self.is_placing_building {
                                self.has_parent_candidate = Some(x);
                            }
                        }
                    }
                }
            }
            _ => (),
        }
    }
}

/// Finds `u8 tile_states[2][0x30]` from update_building_placement_state, which
/// clears the layer `a6` with `memset(&tile_states[a6], error, 0x30)` when the
/// position is outside the map.
pub(crate) fn building_placement_tile_states<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    update_building_placement_state: E::VirtualAddress,
) -> Option<Operand<'e>> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let mut analyzer = BuildingPlacementTileStatesAnalyzer::<E> {
        result: None,
        arg_cache: &actx.arg_cache,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, update_building_placement_state);
    analysis.analyze(&mut analyzer);
    analyzer.result
}

struct BuildingPlacementTileStatesAnalyzer<'a, 'e, E: ExecutionState<'e>> {
    result: Option<Operand<'e>>,
    arg_cache: &'a ArgCache<'e, E>,
}

impl<'a, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    BuildingPlacementTileStatesAnalyzer<'a, 'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Call(..) = *op {
            let ctx = ctrl.ctx();
            if ctrl.resolve_arg_u32(2).if_constant() != Some(0x30) {
                return;
            }
            let dest = ctrl.resolve_arg(0);
            let layer = ctx.and_const(self.arg_cache.on_entry(5), 0xffff_ffff);
            let result = dest.if_add_with_const()
                .filter(|&(l, _)| {
                    l.if_arithmetic_mul_const(0x30)
                        .is_some_and(|x| x.unwrap_sext().unwrap_and_mask() == layer)
                })
                .map(|(_, c)| c);
            if let Some(c) = result {
                self.result = Some(ctx.constant(c));
                ctrl.end_analysis();
            }
        }
    }
}

pub(crate) struct BuildingPlacementPreviewLayerFuncs<Va: VirtualAddress> {
    pub render_building_placement_preview_layer: Option<Va>,
    pub clear_building_placement_preview_layer: Option<Va>,
}

/// From update_building_placement_preview, finds
/// - render_building_placement_preview_layer, called as `func(1, &screen_pos, null)` and,
///     for an addon's parent building, as `func(0, &screen_pos, &parent_offset)`, with
///     both points on stack.
/// - clear_building_placement_preview_layer, called as `func(1)` immediately followed by
///     `func(0)` when the mouse is outside the game screen.
pub(crate) fn building_placement_preview_layer_funcs<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    update_building_placement_preview: E::VirtualAddress,
) -> BuildingPlacementPreviewLayerFuncs<E::VirtualAddress> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let bump = &actx.bump;
    let mut analyzer = BuildingPlacementPreviewLayerAnalyzer::<E> {
        render_candidates: bumpvec_with_capacity(4, bump),
        clear_candidates: bumpvec_with_capacity(4, bump),
        last_layer_1_call: None,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, update_building_placement_preview);
    analysis.analyze(&mut analyzer);

    let mut result = BuildingPlacementPreviewLayerFuncs {
        render_building_placement_preview_layer: None,
        clear_building_placement_preview_layer: None,
    };
    let mut renders = analyzer.render_candidates.iter()
        .filter(|x| x.1 && x.2)
        .map(|x| x.0);
    let render = renders.next();
    if render.is_none() || renders.next().is_some() {
        return result;
    }
    let mut clears = analyzer.clear_candidates.iter()
        .copied()
        .filter(|&x| Some(x) != render);
    let clear = clears.next();
    if clears.next().is_some() {
        return result;
    }
    result.render_building_placement_preview_layer = render;
    result.clear_building_placement_preview_layer = clear;
    result
}

struct BuildingPlacementPreviewLayerAnalyzer<'acx, 'e, E: ExecutionState<'e>> {
    /// (func, called with (1, stack, 0), called with (0, stack, stack))
    render_candidates: BumpVec<'acx, (E::VirtualAddress, bool, bool)>,
    /// Functions called with 1 and then 0 with no other calls between.
    clear_candidates: BumpVec<'acx, E::VirtualAddress>,
    last_layer_1_call: Option<E::VirtualAddress>,
}

impl<'acx, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    BuildingPlacementPreviewLayerAnalyzer<'acx, 'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Call(dest) = *op {
            let Some(dest) = ctrl.resolve_va(dest) else {
                self.last_layer_1_call = None;
                return;
            };
            let ctx = ctrl.ctx();
            let is_stack = |op: Operand<'e>| {
                op.if_memory().is_none() &&
                    op.iter_no_mem_addr().any(|x| x.if_register() == Some(4))
            };
            let layer = ctrl.resolve_arg_u32(0).if_constant();
            if layer == Some(1) || layer == Some(0) {
                let arg2 = ctrl.resolve_arg(1);
                let arg3 = ctrl.resolve_arg(2);
                if is_stack(arg2) {
                    let placed = layer == Some(1) && arg3 == ctx.const_0();
                    let parent = layer == Some(0) && is_stack(arg3);
                    if placed || parent {
                        let index = match self.render_candidates.iter()
                            .position(|x| x.0 == dest)
                        {
                            Some(s) => s,
                            None => {
                                self.render_candidates.push((dest, false, false));
                                self.render_candidates.len() - 1
                            }
                        };
                        let entry = &mut self.render_candidates[index];
                        entry.1 |= placed;
                        entry.2 |= parent;
                    }
                }
            }
            let layer = ctrl.resolve_arg_u8(0).if_constant();
            if layer == Some(1) {
                self.last_layer_1_call = Some(dest);
            } else {
                if layer == Some(0) && self.last_layer_1_call == Some(dest) {
                    if !self.clear_candidates.contains(&dest) {
                        self.clear_candidates.push(dest);
                    }
                }
                self.last_layer_1_call = None;
            }
        }
    }

    fn branch_start(&mut self, _ctrl: &mut Control<'e, '_, '_, Self>) {
        self.last_layer_1_call = None;
    }
}

pub(crate) struct StartBuildingPlacement<Va: VirtualAddress> {
    pub start_building_placement: Option<Va>,
    pub configure_building_placement_preview_layer: Option<Va>,
}

/// Finds start_building_placement(order, unit_id, builder) from functions writing
/// `is_placing_building = 1`; it then calls
/// configure_building_placement_preview_layer(1, unit_id, _), which stores unit_id to
/// building_placement_unit_ids[1].
pub(crate) fn start_building_placement<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    functions: &FunctionFinder<'_, 'e, E>,
    is_placing_building: Operand<'e>,
    building_placement_unit_ids: Operand<'e>,
) -> StartBuildingPlacement<E::VirtualAddress> {
    let mut result = StartBuildingPlacement {
        start_building_placement: None,
        configure_building_placement_preview_layer: None,
    };
    let Some(is_placing_addr) = is_placing_building.if_mem32()
        .and_then(|x| x.if_constant_address())
        .map(|x| E::VirtualAddress::from_u64(x)) else { return result };
    let Some(unit_ids) = building_placement_unit_ids.if_constant() else { return result };
    let binary = actx.binary;
    let ctx = actx.ctx;
    let funcs = functions.functions();
    let global_refs = functions.find_functions_using_global(actx, is_placing_addr);
    let mut found = None;
    for global_ref in global_refs.iter() {
        let use_address = global_ref.use_address;
        let entry_result = entry_of_until(binary, &funcs, use_address, |entry| {
            let mut analyzer = StartBuildingPlacementAnalyzer::<E> {
                result: EntryOf::Retry,
                use_address,
                is_placing_building,
                placed_unit_id: unit_ids.wrapping_add(2),
                arg_cache: &actx.arg_cache,
                is_placing_set: false,
                inline_depth: 0,
                inline_found: false,
            };
            let mut analysis = FuncAnalysis::new(binary, ctx, entry);
            analysis.analyze(&mut analyzer);
            analyzer.result
        }).into_option_with_entry();
        if single_result_assign(entry_result, &mut found) {
            break;
        }
    }
    if let Some((start, configure)) = found {
        result.start_building_placement = Some(start);
        result.configure_building_placement_preview_layer = Some(configure);
    }
    result
}

struct StartBuildingPlacementAnalyzer<'a, 'e, E: ExecutionState<'e>> {
    result: EntryOf<E::VirtualAddress>,
    use_address: E::VirtualAddress,
    is_placing_building: Operand<'e>,
    /// Address of building_placement_unit_ids[1]
    placed_unit_id: u64,
    arg_cache: &'a ArgCache<'e, E>,
    is_placing_set: bool,
    inline_depth: u8,
    inline_found: bool,
}

impl<'a, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    StartBuildingPlacementAnalyzer<'a, 'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        let unit_id = ctx.and_const(self.arg_cache.on_entry(1), 0xffff);
        if self.inline_depth != 0 {
            match *op {
                Operation::Move(DestOperand::Memory(ref mem), value)
                    if mem.size == MemAccessSize::Mem16 =>
                {
                    let mem = ctrl.resolve_mem(mem);
                    let ok = mem.if_constant_address() == Some(self.placed_unit_id) &&
                        ctx.and_const(ctrl.resolve(value), 0xffff) == unit_id;
                    if ok {
                        self.inline_found = true;
                        ctrl.end_analysis();
                    }
                }
                Operation::Call(..) => {
                    ctrl.end_analysis();
                }
                _ => (),
            }
            return;
        }
        let retry = matches!(self.result, EntryOf::Retry);
        if retry && ctrl.instruction_contains_address(self.use_address) {
            self.result = EntryOf::Stop;
        }
        match *op {
            Operation::Move(DestOperand::Memory(ref mem), value)
                if mem.size == MemAccessSize::Mem32 =>
            {
                if ctrl.resolve(value) == ctx.const_1() {
                    let mem = ctrl.resolve_mem(mem);
                    if ctx.memory(&mem) == self.is_placing_building {
                        self.is_placing_set = true;
                    }
                }
            }
            Operation::Call(dest) if self.is_placing_set => {
                let ok = ctrl.resolve_arg_u32(0) == ctx.const_1() &&
                    ctrl.resolve_arg_u16(1) == unit_id;
                if ok {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        self.inline_depth = 1;
                        self.inline_found = false;
                        ctrl.analyze_with_current_state(self, dest);
                        self.inline_depth = 0;
                        if self.inline_found {
                            self.result = EntryOf::Ok(dest);
                            ctrl.end_analysis();
                        }
                    }
                }
            }
            _ => (),
        }
    }
}

pub(crate) struct BuildingPlacementOverlays<Va: VirtualAddress> {
    pub initialize_building_placement_special_overlays: Option<Va>,
    pub create_unit_placement_overlay: Option<Va>,
    pub refresh_building_placement_overlays: Option<Va>,
    pub clear_building_placement_overlays: Option<Va>,
}

/// Finds a function that start_building_placement calls which loops through units of
/// player 11 starting from `get_first_player_unit(0xb)`, calling
/// create_unit_placement_overlay(this = unit, building_placement_unit_ids[1]) and storing
/// whether any overlay was created to a u8 global.
/// That function is initialize_building_placement_special_overlays if it checks
/// building_placement_unit_ids[1] (passing it to a function) before the loop. Older
/// builds have a separate loop function for each kind of building, and the check
/// choosing between them is inlined to the callers, so
/// initialize_building_placement_special_overlays doesn't exist there.
///
/// refresh_building_placement_overlays is the function that checks that u8 global,
/// calls clear_building_placement_overlays, clears the u8 global and then calls or
/// jumps to the loop function.
/// clear_building_placement_overlays is verified to read placement_images.
pub(crate) fn building_placement_overlays<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    functions: &FunctionFinder<'_, 'e, E>,
    start_building_placement: E::VirtualAddress,
    building_placement_unit_ids: Operand<'e>,
    placement_images: Operand<'e>,
) -> BuildingPlacementOverlays<E::VirtualAddress> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let bump = &actx.bump;
    let mut result = BuildingPlacementOverlays {
        initialize_building_placement_special_overlays: None,
        create_unit_placement_overlay: None,
        refresh_building_placement_overlays: None,
        clear_building_placement_overlays: None,
    };
    let Some(unit_ids) = building_placement_unit_ids.if_constant() else { return result };
    let Some(placement_images) = placement_images.if_constant() else { return result };
    let mut analyzer = InitPlacementOverlaysAnalyzer::<E> {
        binary,
        placed_unit_id: ctx.mem16c(unit_ids.wrapping_add(2)),
        checked: bumpvec_with_capacity(0x20, bump),
        result: None,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, start_building_placement);
    analysis.analyze(&mut analyzer);
    let Some(found) = analyzer.result else { return result };
    let loop_func = found.loop_func;
    if found.checks_placed_unit_id {
        result.initialize_building_placement_special_overlays = Some(loop_func);
    }
    result.create_unit_placement_overlay = Some(found.create);
    let flag = found.flag;

    let Some(flag_addr) = flag.if_constant_address() else { return result };
    let image_size = E::struct_layouts().image_size();
    let placement_images_end = placement_images.wrapping_add(image_size * 0x40);
    let mut global_refs =
        functions.find_functions_using_global(actx, E::VirtualAddress::from_u64(flag_addr));
    global_refs.sort_unstable_by_key(|x| x.func_entry);
    global_refs.dedup_by_key(|x| x.func_entry);
    let mut found = None;
    for global_ref in global_refs.iter() {
        let entry = global_ref.func_entry;
        if entry == loop_func {
            continue;
        }
        let mut analyzer = RefreshPlacementOverlaysAnalyzer::<E> {
            loop_func,
            flag,
            last_call: None,
            clear: None,
            reaches_loop_func: false,
        };
        let mut analysis = FuncAnalysis::new(binary, ctx, entry);
        analysis.analyze(&mut analyzer);
        let Some(clear) = analyzer.clear else { continue };
        if !analyzer.reaches_loop_func {
            continue;
        }
        let mut analyzer = ClearPlacementOverlaysAnalyzer::<E> {
            placement_images,
            placement_images_end,
            reads_placement_images: false,
            phantom: Default::default(),
        };
        let mut analysis = FuncAnalysis::new(binary, ctx, clear);
        analysis.analyze(&mut analyzer);
        if analyzer.reads_placement_images {
            if single_result_assign(Some((entry, clear)), &mut found) {
                break;
            }
        }
    }
    if let Some((refresh, clear)) = found {
        result.refresh_building_placement_overlays = Some(refresh);
        result.clear_building_placement_overlays = Some(clear);
    }
    result
}

struct InitPlacementOverlaysAnalyzer<'acx, 'e, E: ExecutionState<'e>> {
    binary: &'e BinaryFile<E::VirtualAddress>,
    /// Mem16[building_placement_unit_ids + 2]
    placed_unit_id: Operand<'e>,
    checked: BumpVec<'acx, E::VirtualAddress>,
    result: Option<PlayerUnitOverlayLoop<'e, E::VirtualAddress>>,
}

struct PlayerUnitOverlayLoop<'e, Va: VirtualAddress> {
    loop_func: Va,
    create: Va,
    /// u8 global set when an overlay was created
    flag: MemAccess<'e>,
    /// True if loop_func passes building_placement_unit_ids[1] to a function before
    /// getting the first unit.
    checks_placed_unit_id: bool,
}

impl<'acx, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    InitPlacementOverlaysAnalyzer<'acx, 'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Call(dest) = *op {
            let Some(dest) = ctrl.resolve_va(dest) else { return };
            if self.checked.contains(&dest) {
                return;
            }
            self.checked.push(dest);
            let ctx = ctrl.ctx();
            let mut analyzer = PlayerUnitOverlayLoopAnalyzer::<E> {
                placed_unit_id: self.placed_unit_id,
                create: None,
                create_conflict: false,
                flag: None,
                inline_depth: 0,
                player_unit_seen: false,
                checks_placed_unit_id: false,
            };
            let mut analysis = FuncAnalysis::new(self.binary, ctx, dest);
            analysis.analyze(&mut analyzer);
            if let (Some(create), Some(flag)) = (analyzer.create, analyzer.flag) {
                if !analyzer.create_conflict {
                    self.result = Some(PlayerUnitOverlayLoop {
                        loop_func: dest,
                        create,
                        flag,
                        checks_placed_unit_id: analyzer.checks_placed_unit_id,
                    });
                    ctrl.end_analysis();
                }
            }
        }
    }
}

/// Custom(0) is a unit of player 11; calls with `get_first_player_unit(0xb)` shape and
/// calls with this = Custom(0) (e.g. next unit of player) return Custom(0).
/// Custom(1) is the result of create_unit_placement_overlay.
///
/// Some builds call create_unit_placement_overlay and set the u8 global in a separate
/// `func(Unit *unit)` (cdecl on 32-bit); calls with Custom(0) as the first argument are
/// inlined for that.
struct PlayerUnitOverlayLoopAnalyzer<'e, E: ExecutionState<'e>> {
    placed_unit_id: Operand<'e>,
    create: Option<E::VirtualAddress>,
    create_conflict: bool,
    /// First constant u8 store after create_unit_placement_overlay call
    flag: Option<MemAccess<'e>>,
    inline_depth: u8,
    player_unit_seen: bool,
    checks_placed_unit_id: bool,
}

impl<'e, E: ExecutionState<'e>> PlayerUnitOverlayLoopAnalyzer<'e, E> {
    fn skip_call_with_result(ctrl: &mut Control<'e, '_, '_, Self>, result: Operand<'e>) {
        let ctx = ctrl.ctx();
        ctrl.skip_operation();
        ctrl.set_register(0, result);
        ctrl.set_register(1, ctx.new_undef());
        ctrl.set_register(2, ctx.new_undef());
        if E::VirtualAddress::SIZE == 8 {
            for i in 8..12 {
                ctrl.set_register(i, ctx.new_undef());
            }
        }
    }
}

impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for PlayerUnitOverlayLoopAnalyzer<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        match *op {
            Operation::Call(dest) => {
                let player_unit = ctx.custom(0);
                if !self.player_unit_seen && self.inline_depth == 0 {
                    if ctrl.resolve_arg_u16(0) == self.placed_unit_id {
                        self.checks_placed_unit_id = true;
                    }
                }
                let this = ctrl.resolve_register(1);
                if this == player_unit {
                    if ctrl.resolve_arg_thiscall_u16(0) == self.placed_unit_id {
                        if let Some(dest) = ctrl.resolve_va(dest) {
                            match self.create {
                                None => self.create = Some(dest),
                                Some(old) if old != dest => self.create_conflict = true,
                                Some(_) => (),
                            }
                        }
                        Self::skip_call_with_result(ctrl, ctx.custom(1));
                        if E::VirtualAddress::SIZE == 4 {
                            // Thiscall, pops the argument
                            let esp = ctrl.resolve_register(4);
                            ctrl.set_register(4, ctx.add_const(esp, 4));
                        }
                    } else {
                        Self::skip_call_with_result(ctrl, player_unit);
                    }
                } else if ctrl.resolve_arg_u32(0) == ctx.constant(0xb) {
                    self.player_unit_seen = true;
                    Self::skip_call_with_result(ctrl, player_unit);
                } else if self.inline_depth == 0 && ctrl.resolve_arg(0) == player_unit {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        self.inline_depth = 1;
                        ctrl.inline(self, dest);
                        ctrl.skip_operation();
                        self.inline_depth = 0;
                    }
                }
            }
            Operation::Move(DestOperand::Memory(ref mem), _)
                if mem.size == MemAccessSize::Mem8 =>
            {
                if self.create.is_some() && self.flag.is_none() {
                    let mem = ctrl.resolve_mem(mem);
                    if mem.if_constant_address().is_some() {
                        self.flag = Some(mem);
                    }
                }
            }
            _ => (),
        }
    }
}

struct RefreshPlacementOverlaysAnalyzer<'e, E: ExecutionState<'e>> {
    loop_func: E::VirtualAddress,
    flag: MemAccess<'e>,
    /// Destination of the previous call in the current branch
    last_call: Option<E::VirtualAddress>,
    /// Call that was followed by `flag = 0`
    clear: Option<E::VirtualAddress>,
    reaches_loop_func: bool,
}

impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    RefreshPlacementOverlaysAnalyzer<'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        match *op {
            Operation::Call(dest) => {
                let dest = ctrl.resolve_va(dest);
                if dest == Some(self.loop_func) {
                    self.reaches_loop_func = true;
                    self.last_call = None;
                } else {
                    self.last_call = dest;
                }
            }
            Operation::Jump { condition, to } => {
                if ctrl.resolve_va(to) == Some(self.loop_func) {
                    self.reaches_loop_func = true;
                    if ctrl.resolve(condition) == ctx.const_1() {
                        ctrl.end_branch();
                    }
                }
            }
            Operation::Move(DestOperand::Memory(ref mem), value)
                if mem.size == MemAccessSize::Mem8 =>
            {
                if ctrl.resolve_mem(mem) == self.flag &&
                    ctx.and_const(ctrl.resolve(value), 0xff) == ctx.const_0()
                {
                    if let Some(call) = self.last_call {
                        single_result_assign(Some(call), &mut self.clear);
                    }
                }
            }
            _ => (),
        }
    }

    fn branch_start(&mut self, _ctrl: &mut Control<'e, '_, '_, Self>) {
        self.last_call = None;
    }
}

struct ClearPlacementOverlaysAnalyzer<'e, E: ExecutionState<'e>> {
    placement_images: u64,
    placement_images_end: u64,
    reads_placement_images: bool,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for ClearPlacementOverlaysAnalyzer<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Move(_, value) = *op {
            let value = ctrl.resolve(value);
            if let Some(mem) = value.if_memory() {
                let offset = mem.address().1;
                if offset >= self.placement_images && offset < self.placement_images_end {
                    self.reads_placement_images = true;
                    ctrl.end_analysis();
                }
            }
        }
    }
}
