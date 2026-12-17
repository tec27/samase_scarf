use bumpalo::collections::Vec as BumpVec;

use scarf::{DestOperand, Operand, Operation};
use scarf::analysis::{self, Control, FuncAnalysis};
use scarf::exec_state::{ExecutionState, VirtualAddress as VirtualAddressTrait};
use scarf::operand::{ArithOpType, MemAccessSize, OperandCtx};

use crate::analysis::{AnalysisCtx, ArgCache};
use crate::analysis_find::{EntryOf, FunctionFinder, entry_of_until, find_bytes};
use crate::analysis_state::{AnalysisState, StateEnum, IsReplayState, StepNetworkState};
use crate::call_tracker::{CallTracker};
use crate::switch::CompleteSwitch;
use crate::struct_layouts;
use crate::util::{
    ControlExt, MemAccessExt, OptionExt, OperandExt, read_u32_at,
    if_arithmetic_eq_neq, is_global, is_stack_address, bumpvec_with_capacity,
    seems_assertion_call, single_result_assign, ExecStateExt,
};

#[derive(Clone, Debug)]
pub struct Selections<'e> {
    pub unique_command_user: Option<Operand<'e>>,
    pub selections: Option<Operand<'e>>,
}

#[derive(Clone, Debug)]
pub struct StepNetwork<'e, Va: VirtualAddressTrait> {
    pub receive_storm_turns: Option<Va>,
    pub process_commands: Option<Va>,
    pub process_lobby_commands: Option<Va>,
    pub net_player_flags: Option<Operand<'e>>,
    pub player_turns: Option<Operand<'e>>,
    pub player_turns_size: Option<Operand<'e>>,
    pub network_ready: Option<Operand<'e>>,
    pub storm_command_user: Option<Operand<'e>>,
}

pub(crate) struct StepReplayCommands<'e, Va: VirtualAddressTrait> {
    pub replay_end: Option<Va>,
    pub replay_header: Option<Operand<'e>>,
}

pub(crate) struct OutgoingCommands<'e> {
    pub outgoing_command_buffer: Option<Operand<'e>>,
    pub outgoing_command_length: Option<Operand<'e>>,
}

pub(crate) struct TurnTimer<'e, Va: VirtualAddressTrait> {
    pub advance_turn_timer_and_step_network: Option<Va>,
    pub turn_timer_accumulator: Option<Operand<'e>>,
    pub network_waiting_for_turns: Option<Operand<'e>>,
}

pub(crate) struct TurnDurations<'e, Va: VirtualAddressTrait> {
    pub recompute_turn_durations: Option<Va>,
    pub turn_duration_by_speed: Option<Operand<'e>>,
}

pub(crate) struct StormTurnGlobals<'e, Va: VirtualAddressTrait> {
    pub storm_receive_turns: Option<Va>,
    pub storm_turn_base: Option<Operand<'e>>,
    pub storm_turn_min_interval: Option<Operand<'e>>,
    pub storm_turn_lag_threshold: Option<Operand<'e>>,
}

pub(crate) struct PrintText<Va: VirtualAddressTrait> {
    pub print_text: Option<Va>,
    pub add_to_replay_data: Option<Va>,
}

pub(crate) struct CancelUnit<Va: VirtualAddressTrait> {
    pub cancel_unit: Option<Va>,
}

pub(crate) struct Cloak<Va: VirtualAddressTrait> {
    pub start_cloaking: Option<Va>,
}

pub(crate) struct Morph<Va: VirtualAddressTrait> {
    pub prepare_build_unit: Option<Va>,
}

pub(crate) struct CommandRequirementChecks<Va: VirtualAddressTrait> {
    pub check_order_requirements: Option<Va>,
    pub check_tech_use_requirements: Option<Va>,
    pub next_command_selected_unit: Option<Va>,
}

pub(crate) struct Colors<'e> {
    pub use_rgb: Option<Operand<'e>>,
    pub rgb_colors: Option<Operand<'e>>,
    pub disable_choice: Option<Operand<'e>>,
    pub use_map_set_rgb: Option<Operand<'e>>,
    pub game_lobby: Option<Operand<'e>>,
    pub in_lobby_or_game: Option<Operand<'e>>,
}

pub(crate) fn print_text<'e, E: ExecutionState<'e>>(
    analysis: &AnalysisCtx<'e, E>,
    process_commands: E::VirtualAddress,
    process_commands_switch: &CompleteSwitch<'e>,
) -> PrintText<E::VirtualAddress> {
    struct Analyzer<'a, 'e, E: ExecutionState<'e>> {
        ctx: OperandCtx<'e>,
        result: &'a mut PrintText<E::VirtualAddress>,
        branch: E::VirtualAddress,
        before_switch: bool,
    }

    impl<'a, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for Analyzer<'a, 'e, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
            match *op {
                Operation::Call(dest) => {
                    if self.before_switch {
                        return;
                    }
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        let arg1 = ctrl.resolve_arg(0);
                        let arg2 = ctrl.resolve_arg(1);
                        if self.result.print_text.is_none() {
                            if let Some(mem) = arg2.if_mem8() {
                                let offset_1 = mem.with_offset_size(1, MemAccessSize::Mem8)
                                    .address_op(self.ctx);
                                if offset_1 == arg1 {
                                    self.result.print_text = Some(dest);
                                }
                            }
                        } else {
                            if arg2.if_constant() == Some(0x52) {
                                self.result.add_to_replay_data = Some(dest);
                                ctrl.end_analysis();
                            }
                        }
                    }
                }
                Operation::Jump { to, .. } => {
                    if to.if_constant().is_none() {
                        if self.before_switch {
                            self.before_switch = false;
                            ctrl.clear_all_branches();
                            ctrl.end_branch();
                            ctrl.add_branch_with_current_state(self.branch);
                        } else {
                            ctrl.end_branch();
                        }
                    }
                }
                _ => (),
            }
        }
    }

    let binary = analysis.binary;
    let ctx = analysis.ctx;

    // print_text is called for packet 0x5c as print_text(data + 2, data[1])
    // And followed by add_to_replay_data(data, 0x52)
    let mut result = PrintText {
        print_text: None,
        add_to_replay_data: None,
    };
    let branch = match process_commands_switch.branch(binary, ctx, 0x5c) {
        Some(s) => s,
        None => return result,
    };

    let mut analyzer = Analyzer::<E> {
        before_switch: true,
        ctx,
        branch,
        result: &mut result,
    };
    let mut exec_state = E::initial_state(ctx, binary);
    // Set arg3 to 1 so the replay-specific switch will be skipped
    exec_state.move_resolved(
        &DestOperand::from_oper(analysis.arg_cache.on_entry(2)),
        ctx.const_1(),
    );
    let mut analysis =
        FuncAnalysis::custom_state(binary, ctx, process_commands, exec_state, Default::default());
    analysis.analyze(&mut analyzer);
    result
}

/// show_game_message(text, duration) adds a message line to the in-game message area,
/// without any player name formatting that print_text does. duration is a display time in
/// milliseconds, most callers pass 0.
///
/// The resume command (0x11) handler formats "<player> has resumed the game" with
/// `snprintf(buffer, 0x80, ...)` and then calls show_game_message(buffer, 0).
/// The handler may be inlined in the process_commands switch case or a separate function.
pub(crate) fn show_game_message<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    process_commands: E::VirtualAddress,
    process_commands_switch: &CompleteSwitch<'e>,
) -> Option<E::VirtualAddress> {
    struct Analyzer<'e, E: ExecutionState<'e>> {
        result: Option<E::VirtualAddress>,
        case_branch: E::VirtualAddress,
        before_switch: bool,
        inline_depth: u8,
        format_buffer: Option<Operand<'e>>,
    }

    impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for Analyzer<'e, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
            match *op {
                Operation::Call(dest) => {
                    if self.before_switch {
                        return;
                    }
                    let Some(dest) = ctrl.resolve_va(dest) else { return };
                    let arg1 = ctrl.resolve_arg(0);
                    let arg2 = ctrl.resolve_arg_u32(1);
                    if arg2.if_constant() == Some(0x80) {
                        self.format_buffer = Some(arg1);
                        return;
                    }
                    if arg2 == ctrl.ctx().const_0() && Some(arg1) == self.format_buffer {
                        self.result = Some(dest);
                        ctrl.end_analysis();
                        return;
                    }
                    if self.inline_depth == 0 {
                        self.inline_depth += 1;
                        ctrl.analyze_with_current_state(self, dest);
                        self.inline_depth -= 1;
                        if self.result.is_some() {
                            ctrl.end_analysis();
                        }
                    }
                }
                Operation::Jump { to, .. } => {
                    if to.if_constant().is_none() {
                        if self.before_switch {
                            self.before_switch = false;
                            ctrl.clear_all_branches();
                            ctrl.end_branch();
                            ctrl.add_branch_with_current_state(self.case_branch);
                        } else {
                            ctrl.end_branch();
                        }
                    }
                }
                _ => (),
            }
        }
    }

    let binary = actx.binary;
    let ctx = actx.ctx;
    let case_branch = process_commands_switch.branch(binary, ctx, 0x11)?;
    let mut analyzer = Analyzer::<E> {
        result: None,
        case_branch,
        before_switch: true,
        inline_depth: 0,
        format_buffer: None,
    };
    let mut exec_state = E::initial_state(ctx, binary);
    // Set arg3 to 1 so the replay-specific switch will be skipped
    exec_state.move_resolved(
        &DestOperand::from_oper(actx.arg_cache.on_entry(2)),
        ctx.const_1(),
    );
    let mut analysis =
        FuncAnalysis::custom_state(binary, ctx, process_commands, exec_state, Default::default());
    analysis.analyze(&mut analyzer);
    analyzer.result
}

pub(crate) fn command_lengths<'e, E: ExecutionState<'e>>(
    analysis: &AnalysisCtx<'e, E>,
) -> Vec<u32> {
    let rdata = analysis.binary_sections.rdata;
    static NEEDLE: &[u8] = &[
        0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff,
        0x1, 0, 0, 0,
        0x21, 0, 0, 0,
        0x21, 0, 0, 0,
        0x1, 0, 0, 0,
        0x1a, 0, 0, 0,
        0x1a, 0, 0, 0,
        0x1a, 0, 0, 0,
        0x8, 0, 0, 0,
        0x3, 0, 0, 0,
        0x5, 0, 0, 0,
        0x2, 0, 0, 0,
        0x1, 0, 0, 0,
        0x1, 0, 0, 0,
        0x5, 0, 0, 0,
        0x3, 0, 0, 0,
        0xa, 0, 0, 0,
        0xb, 0, 0, 0,
        0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff,
        0x1, 0, 0, 0,
    ];
    let bump = &analysis.bump;
    let results = find_bytes(bump, &rdata.data, NEEDLE);
    test_assert_eq!(results.len(), 1);
    let mut result = results.first().map(|&start| {
        let mut pos = NEEDLE.len() as u32;
        loop {
            let len = read_u32_at(&rdata, start + pos).unwrap_or_else(|| !1);
            if len != !0 && len > 0x200 {
                break;
            }
            pos += 4;
        }
        let mut vec = Vec::new();
        for i in 0..(pos / 4) {
            vec.push(read_u32_at(&rdata, start + i * 4).unwrap_or_else(|| !0));
        }
        vec
    }).unwrap_or_else(|| Vec::new());
    // This is not correct in the lookup table for some reason
    if let Some(cmd_37) = result.get_mut(0x37) {
        *cmd_37 = 7;
    }
    while result.last().cloned() == Some(!0) {
        result.pop();
    }
    result
}

pub(crate) fn send_command<'e, E: ExecutionState<'e>>(
    analysis: &AnalysisCtx<'e, E>,
    firegraft: &crate::FiregraftAddresses<E::VirtualAddress>,
) -> Option<E::VirtualAddress> {
    let binary = analysis.binary;
    let ctx = analysis.ctx;

    let &button_sets = firegraft.buttonsets.first()?;
    let stim_func = struct_layouts::button_set_index_to_action(binary, button_sets, 0, 5)?;

    let mut analysis = FuncAnalysis::new(binary, ctx, stim_func);
    let mut analyzer = FindSendCommand::<E> {
        result: None,
        is_inlining: false,
    };
    analysis.analyze(&mut analyzer);
    analyzer.result
}

struct FindSendCommand<'e, E: ExecutionState<'e>> {
    result: Option<E::VirtualAddress>,
    is_inlining: bool,
}

impl<'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for FindSendCommand<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        match *op {
            Operation::Call(dest) => {
                if let Some(dest) = ctrl.resolve_va(dest) {
                    // Check if calling send_command(&[COMMAND_STIM], 1)
                    let arg1 = ctrl.resolve_arg(0);
                    let arg1_addr = ctx.mem_access(arg1, 0, MemAccessSize::Mem8);
                    let arg1_inner = ctrl.read_memory(&arg1_addr);
                    if arg1_inner.if_constant() == Some(0x36) {
                        let arg2 = ctrl.resolve_arg(1);
                        if arg2.if_constant() == Some(1) {
                            if single_result_assign(Some(dest), &mut self.result) {
                                ctrl.end_analysis();
                            }
                            return;
                        }
                    }

                    if !self.is_inlining {
                        self.is_inlining = true;
                        ctrl.analyze_with_current_state(self, dest);
                        self.is_inlining = false;
                        if self.result.is_some() && !crate::test_assertions() {
                            ctrl.end_analysis();
                        }
                    }
                }
            }
            _ => (),
        }
    }
}

/// Finds `outgoing_command_buffer` and `outgoing_command_length` from `send_command`.
///
/// `send_command` appends a command record to the local buffer with a tail call equivalent to
///   string_concat(&outgoing_command_buffer[outgoing_command_length], src, len);
///   outgoing_command_length += len;
/// The two globals are anchored together: the concat destination is the constant buffer base
/// indexed by the length global, and immediately after the length global is incremented by the
/// (argument) append length. That pairing survives recompiles independently of any address.
pub(crate) fn outgoing_commands<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    send_command: E::VirtualAddress,
) -> OutgoingCommands<'e> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let mut result = OutgoingCommands {
        outgoing_command_buffer: None,
        outgoing_command_length: None,
    };
    let mut analyzer = OutgoingCommandsAnalyzer::<E> {
        result: &mut result,
        concat_candidate: None,
        phantom: Default::default(),
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, send_command);
    analysis.analyze(&mut analyzer);
    result
}

struct OutgoingCommandsAnalyzer<'a, 'e, E: ExecutionState<'e>> {
    result: &'a mut OutgoingCommands<'e>,
    // (buffer_const_operand, length_mem_operand) of the last string_concat-shaped call
    concat_candidate: Option<(Operand<'e>, Operand<'e>)>,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'a, 'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for OutgoingCommandsAnalyzer<'a, 'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        match *op {
            Operation::Call(_) => {
                // string_concat(&outgoing_command_buffer[outgoing_command_length], ..)
                // => arg1 has shape `buffer_const + Mem32[outgoing_command_length]`
                // (the length index may be sign-extended to pointer width on 64bit)
                let arg1 = ctrl.resolve_arg(0);
                if let Some((l, r)) = arg1.if_arithmetic_add() {
                    let buffer_len = match (l.if_constant(), r.if_constant()) {
                        (Some(_), None) => Some((l, r)),
                        (None, Some(_)) => Some((r, l)),
                        _ => None,
                    };
                    if let Some((buffer, len)) = buffer_len {
                        let len_mem = len.unwrap_sext();
                        let is_global_len = len_mem.if_memory()
                            .filter(|m| m.size == MemAccessSize::Mem32)
                            .filter(|m| m.is_global())
                            .is_some();
                        if is_global_len {
                            self.concat_candidate = Some((buffer, len_mem));
                        }
                    }
                }
            }
            Operation::Move(ref dest, val) => {
                if let DestOperand::Memory(mem) = dest {
                    if mem.size == MemAccessSize::Mem32 {
                        let dest = ctrl.resolve_mem(mem);
                        if dest.is_global() {
                            let dest_op = ctx.memory(&dest);
                            // outgoing_command_length += len (truncated to 32bit on 64bit builds)
                            let val = ctrl.resolve(val).unwrap_and_mask();
                            let is_increment = val.if_arithmetic_add()
                                .map(|(l, r)| l == dest_op || r == dest_op)
                                .unwrap_or(false);
                            if is_increment {
                                if let Some((buffer, len_mem)) = self.concat_candidate {
                                    if len_mem == dest_op {
                                        self.result.outgoing_command_buffer = Some(buffer);
                                        self.result.outgoing_command_length = Some(dest_op);
                                        ctrl.end_analysis();
                                    }
                                }
                            }
                        }
                    }
                }
            }
            _ => (),
        }
    }
}

/// Finds `flush_outgoing_command_turn`.
///
/// Anchored on the empty-turn keep-alive seed + reset that bracket the function:
///   if (outgoing_command_length == 0) { outgoing_command_buffer[0] = 5; outgoing_command_length = 1; }
///   ... send_turn_message(.., &outgoing_command_buffer, outgoing_command_length) ...
///   outgoing_command_length = 0;
/// (cmd id 5 = the empty-turn keep-alive). On some (older) builds the compiler also inlines a copy
/// of this body into the latency loop, so the seed+reset pattern is not always unique. The real
/// standalone `flush_outgoing_command_turn` is the one `send_command` calls from its overflow path
/// (an inliner is never a callee), so that call relationship breaks the tie.
pub(crate) fn flush_outgoing_command_turn<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    send_command: E::VirtualAddress,
    outgoing_command_buffer: Operand<'e>,
    outgoing_command_length: Operand<'e>,
    functions: &FunctionFinder<'_, 'e, E>,
) -> Option<E::VirtualAddress> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let bump = &actx.bump;
    let buffer_addr = outgoing_command_buffer.if_constant()?;
    let length_addr = outgoing_command_length.if_memory()?.if_constant_address()?;
    let buffer_va = E::VirtualAddress::from_u64(buffer_addr);

    let mut refs = functions.find_functions_using_global(actx, buffer_va);
    refs.sort_unstable_by_key(|x| x.func_entry);
    refs.dedup_by_key(|x| x.func_entry);
    let funcs = functions.functions();

    let mut candidates = bumpvec_with_capacity(4, bump);
    for global_ref in refs.iter() {
        let entry = entry_of_until(binary, &funcs, global_ref.use_address, |entry| {
            let mut analysis = FuncAnalysis::new(binary, ctx, entry);
            let mut analyzer = FindFlushOutgoing::<E> {
                result: EntryOf::Retry,
                buffer_addr,
                length_addr,
                seen_seed_buffer: false,
                seen_seed_length: false,
                phantom: Default::default(),
            };
            analysis.analyze(&mut analyzer);
            analyzer.result
        }).into_option_with_entry().map(|x| x.0);
        if let Some(entry) = entry {
            if !candidates.contains(&entry) {
                candidates.push(entry);
            }
        }
    }
    match candidates.len() {
        0 => None,
        1 => Some(candidates[0]),
        _ => {
            // Multiple seed+reset bodies (standalone flush + an inlined copy). Keep the one
            // send_command calls directly.
            let mut analysis = FuncAnalysis::new(binary, ctx, send_command);
            let mut analyzer = FlushCalledBySendCommand::<E> {
                candidates: &candidates,
                result: None,
                phantom: Default::default(),
            };
            analysis.analyze(&mut analyzer);
            analyzer.result
        }
    }
}

struct FlushCalledBySendCommand<'a, 'e, E: ExecutionState<'e>> {
    candidates: &'a [E::VirtualAddress],
    result: Option<E::VirtualAddress>,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'a, 'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for FlushCalledBySendCommand<'a, 'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Call(dest) = *op {
            if let Some(dest) = ctrl.resolve_va(dest) {
                if self.candidates.contains(&dest) {
                    self.result = Some(dest);
                    ctrl.end_analysis();
                }
            }
        }
    }
}

struct FindFlushOutgoing<'e, E: ExecutionState<'e>> {
    result: EntryOf<()>,
    buffer_addr: u64,
    length_addr: u64,
    seen_seed_buffer: bool,
    seen_seed_length: bool,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for FindFlushOutgoing<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Move(ref dest, val) = *op {
            if let DestOperand::Memory(mem) = dest {
                let dest = ctrl.resolve_mem(mem);
                if let Some(addr) = dest.if_constant_address() {
                    let val = ctrl.resolve(val);
                    if addr == self.buffer_addr && val.if_constant() == Some(5) {
                        self.seen_seed_buffer = true;
                    } else if addr == self.length_addr {
                        match val.if_constant() {
                            // outgoing_command_length = 1: keep-alive seed length
                            Some(1) => self.seen_seed_length = true,
                            // outgoing_command_length = 0: reset after sending the turn.
                            // This reset (paired with the keep-alive seed) is unique to flush,
                            // disambiguating it from any sibling that only seeds the buffer.
                            Some(0) => {
                                if self.seen_seed_buffer && self.seen_seed_length {
                                    self.result = EntryOf::Ok(());
                                    ctrl.end_analysis();
                                }
                            }
                            _ => (),
                        }
                    }
                }
            }
        }
    }
}

/// Finds `send_turn_message`.
///
/// It is the call inside `flush_outgoing_command_turn` that hands the assembled turn to Storm:
///   send_turn_message(.., .., &outgoing_command_buffer, outgoing_command_length);
///   outgoing_command_length = 0;
/// The anti-tamper obfuscation corrupts scarf's argument tracking at that call (the buffer/length
/// args resolve to undefined memory), so the call is pinned positionally instead: it is the call
/// immediately preceding the `outgoing_command_length = 0` reset. The sync-command emitter is only
/// invoked *after* the reset, so the last call before it is unambiguously `send_turn_message`.
pub(crate) fn send_turn_message<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    flush_outgoing_command_turn: E::VirtualAddress,
    outgoing_command_length: Operand<'e>,
) -> Option<E::VirtualAddress> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let length_addr = outgoing_command_length.if_memory()?.if_constant_address()?;
    let mut result = None;
    let mut analyzer = FindSendTurnMessage::<E> {
        result: &mut result,
        length_addr,
        candidate: None,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, flush_outgoing_command_turn);
    analysis.analyze(&mut analyzer);
    result
}

struct FindSendTurnMessage<'a, 'e, E: ExecutionState<'e>> {
    result: &'a mut Option<E::VirtualAddress>,
    length_addr: u64,
    candidate: Option<E::VirtualAddress>,
}

impl<'a, 'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for FindSendTurnMessage<'a, 'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match *op {
            Operation::Call(dest) => {
                if let Some(dest) = ctrl.resolve_va(dest) {
                    self.candidate = Some(dest);
                }
            }
            Operation::Move(ref dest, val) => {
                if let DestOperand::Memory(mem) = dest {
                    let dest = ctrl.resolve_mem(mem);
                    if dest.if_constant_address() == Some(self.length_addr) &&
                        ctrl.resolve(val).if_constant() == Some(0)
                    {
                        if let Some(candidate) = self.candidate {
                            *self.result = Some(candidate);
                            ctrl.end_analysis();
                        }
                    }
                }
            }
            _ => (),
        }
    }
}

/// Finds `flush_local_turns_to_latency_depth` (the latency pipe loop).
///
///   outstanding = get_outstanding_turn_count();
///   target = builtin_turn_latency;
///   if (sync_active) target += net_user_latency;
///   while (outstanding < target) flush_outgoing_command_turn(++outstanding);
///
/// `step_network` calls it once per turn after the receive pass. Among `step_network`'s direct
/// call targets it is identified by reaching `flush_outgoing_command_turn` — either by calling it,
/// or (on builds that inline flush into the loop) by writing the keep-alive seed `buffer[0] = 5`
/// itself. That signature doesn't depend on `net_user_latency` (absent on old builds).
pub(crate) fn flush_local_turns_to_latency_depth<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    step_network: E::VirtualAddress,
    flush_outgoing_command_turn: E::VirtualAddress,
    outgoing_command_buffer: Operand<'e>,
) -> Option<E::VirtualAddress> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let bump = &actx.bump;
    let buffer_addr = outgoing_command_buffer.if_constant()?;

    let mut collector = CollectCallTargets::<E> {
        targets: bumpvec_with_capacity(0x20, bump),
        phantom: Default::default(),
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, step_network);
    analysis.analyze(&mut collector);
    let targets = collector.targets;

    for &target in targets.iter() {
        if target == flush_outgoing_command_turn {
            continue;
        }
        let mut analyzer = IsFlushLocalTurns::<E> {
            flush: flush_outgoing_command_turn,
            buffer_addr,
            found: false,
            limit: 0x200,
            phantom: Default::default(),
        };
        let mut analysis = FuncAnalysis::new(binary, ctx, target);
        analysis.analyze(&mut analyzer);
        if analyzer.found {
            return Some(target);
        }
    }
    None
}

struct CollectCallTargets<'b, 'e, E: ExecutionState<'e>> {
    targets: BumpVec<'b, E::VirtualAddress>,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'b, 'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for CollectCallTargets<'b, 'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Call(dest) = *op {
            if let Some(dest) = ctrl.resolve_va(dest) {
                if !self.targets.contains(&dest) {
                    self.targets.push(dest);
                }
            }
        }
    }
}

/// Reports whether the analyzed function reaches `flush_outgoing_command_turn`: either by calling
/// it, or (when flush is inlined) by writing the keep-alive seed `buffer[0] = 5`.
struct IsFlushLocalTurns<'e, E: ExecutionState<'e>> {
    flush: E::VirtualAddress,
    buffer_addr: u64,
    found: bool,
    limit: u32,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for IsFlushLocalTurns<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match self.limit.checked_sub(1) {
            Some(s) => self.limit = s,
            None => {
                ctrl.end_analysis();
                return;
            }
        }
        match *op {
            Operation::Call(dest) => {
                if ctrl.resolve_va(dest) == Some(self.flush) {
                    self.found = true;
                    ctrl.end_analysis();
                }
            }
            Operation::Move(ref dest, val) => {
                if let DestOperand::Memory(mem) = dest {
                    let dest = ctrl.resolve_mem(mem);
                    if dest.if_constant_address() == Some(self.buffer_addr) &&
                        ctrl.resolve(val).if_constant() == Some(5)
                    {
                        self.found = true;
                        ctrl.end_analysis();
                    }
                }
            }
            _ => (),
        }
    }
}

/// Finds `get_outstanding_turn_count`.
///
/// It is the first call `flush_local_turns_to_latency_depth` makes:
///   outstanding = get_outstanding_turn_count(&local);
///   if (outstanding == 0) return error;
/// A Storm-boundary helper (reads `storm_provider_ready`, returns a difference of two turn
/// sequence words), so it stays a separate function even on builds that inline flush into the loop.
pub(crate) fn get_outstanding_turn_count<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    flush_local_turns_to_latency_depth: E::VirtualAddress,
) -> Option<E::VirtualAddress> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let mut result = None;
    let mut analyzer = FindGetOutstandingTurnCount::<E> {
        result: &mut result,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, flush_local_turns_to_latency_depth);
    analysis.analyze(&mut analyzer);
    result
}

struct FindGetOutstandingTurnCount<'a, 'e, E: ExecutionState<'e>> {
    result: &'a mut Option<E::VirtualAddress>,
}

impl<'a, 'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for
    FindGetOutstandingTurnCount<'a, 'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Call(dest) = *op {
            // Skip the 64bit stack probe so the first *real* call is taken.
            if ctrl.check_stack_probe() {
                return;
            }
            *self.result = ctrl.resolve_va(dest);
            ctrl.end_analysis();
        }
    }
}

/// Finds `builtin_turn_latency`.
///
/// It is the global loaded as the base of the latency loop target in
/// `flush_local_turns_to_latency_depth`:
///   target = builtin_turn_latency;
///   if (sync_active) target += net_user_latency;
///   while (outstanding < target) flush(..);
/// `sync_active` is seeded to 0 so the `net_user_latency` add is skipped, leaving the loop bound
/// exactly `builtin_turn_latency` — the only global in the loop comparison.
pub(crate) fn builtin_turn_latency<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    flush_local_turns_to_latency_depth: E::VirtualAddress,
    sync_active: Operand<'e>,
) -> Option<Operand<'e>> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let sync_mem = sync_active.if_memory()?;

    let mut state = E::initial_state(ctx, binary);
    state.write_memory(sync_mem, ctx.const_0());
    let mut result = None;
    let mut analyzer = FindBuiltinTurnLatency::<E> {
        result: &mut result,
        sync_active,
        phantom: Default::default(),
    };
    let mut analysis = FuncAnalysis::with_state(
        binary, ctx, flush_local_turns_to_latency_depth, state);
    analysis.analyze(&mut analyzer);
    result
}

struct FindBuiltinTurnLatency<'a, 'e, E: ExecutionState<'e>> {
    result: &'a mut Option<Operand<'e>>,
    sync_active: Operand<'e>,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'a, 'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for FindBuiltinTurnLatency<'a, 'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Jump { condition, .. } = *op {
            let condition = ctrl.resolve(condition);
            // The loop bound `outstanding < builtin_turn_latency` is the only comparison with a
            // global memory operand (sync_active was seeded to a constant).
            let global = condition.iter()
                .filter(|&x| x != self.sync_active)
                .find(|&x| x.if_memory().filter(|m| m.is_global()).is_some());
            if let Some(global) = global {
                *self.result = Some(global);
                ctrl.end_analysis();
            }
        }
    }
}

/// Finds `game_frame_count`.
///
/// `step_network` increments it once per executed turn (`game_frame_count += 1`); it is the only
/// global that is self-incremented by 1 in `step_network`.
pub(crate) fn game_frame_count<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    step_network: E::VirtualAddress,
) -> Option<Operand<'e>> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let mut result = None;
    let mut analyzer = FindGameFrameCount::<E> {
        result: &mut result,
        phantom: Default::default(),
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, step_network);
    analysis.analyze(&mut analyzer);
    result
}

struct FindGameFrameCount<'a, 'e, E: ExecutionState<'e>> {
    result: &'a mut Option<Operand<'e>>,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'a, 'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for FindGameFrameCount<'a, 'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Move(ref dest, val) = *op {
            if let DestOperand::Memory(mem) = dest {
                if mem.size == MemAccessSize::Mem32 {
                    let dest = ctrl.resolve_mem(mem);
                    if dest.is_global() {
                        let dest_op = ctrl.ctx().memory(&dest);
                        let val = ctrl.resolve(val).unwrap_and_mask();
                        if val.if_arithmetic_add_const(1) == Some(dest_op) {
                            *self.result = Some(dest_op);
                            ctrl.end_analysis();
                        }
                    }
                }
            }
        }
    }
}

/// Finds `advance_turn_timer_and_step_network` and the per-turn globals it drives.
///
/// It is the caller of `step_network` whose body drains `turn_timer_accumulator -= 0x3e8` (1000
/// µs/tick). Within it:
///   turn_timer_accumulator -= 1000; ... if (step_network() == 0) { network_waiting_for_turns = 1; }
///   ... if (turns_ready_this_step.b != 0) *out = 1;   // advance one sim frame
/// `turns_ready_this_step` is the only byte global tested-but-never-written here (in contrast to
/// `network_waiting_for_turns`, which is also written).
pub(crate) fn analyze_turn_timer<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    step_network: E::VirtualAddress,
    functions: &FunctionFinder<'_, 'e, E>,
) -> TurnTimer<'e, E::VirtualAddress> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let mut result = TurnTimer {
        advance_turn_timer_and_step_network: None,
        turn_timer_accumulator: None,
        network_waiting_for_turns: None,
    };
    let funcs = functions.functions();
    let callers = functions.find_callers(actx, step_network);
    for caller in callers {
        let found = entry_of_until(binary, &funcs, caller, |entry| {
            let mut analyzer = AnalyzeTurnTimer::<E> {
                turn_timer_accumulator: None,
                network_waiting_for_turns: None,
                has_drain: false,
                phantom: Default::default(),
            };
            let mut analysis = FuncAnalysis::new(binary, ctx, entry);
            analysis.analyze(&mut analyzer);
            if analyzer.has_drain {
                EntryOf::Ok((analyzer.turn_timer_accumulator,
                    analyzer.network_waiting_for_turns))
            } else {
                EntryOf::Retry
            }
        }).into_option_with_entry();
        if let Some((entry, (tta, nwft))) = found {
            result.advance_turn_timer_and_step_network = Some(entry);
            result.turn_timer_accumulator = tta;
            result.network_waiting_for_turns = nwft;
            break;
        }
    }
    result
}

struct AnalyzeTurnTimer<'e, E: ExecutionState<'e>> {
    turn_timer_accumulator: Option<Operand<'e>>,
    network_waiting_for_turns: Option<Operand<'e>>,
    has_drain: bool,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for AnalyzeTurnTimer<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        if let Operation::Move(ref dest, val) = *op {
            if let DestOperand::Memory(mem) = dest {
                let dest = ctrl.resolve_mem(mem);
                if dest.is_global() {
                    if mem.size == MemAccessSize::Mem32 {
                        let dest_op = ctx.memory(&dest);
                        let value = ctrl.resolve(val).unwrap_and_mask();
                        // turn_timer_accumulator -= 0x3e8 (drains 1000 µs/tick)
                        if value.if_arithmetic_sub_const(0x3e8) == Some(dest_op) {
                            self.has_drain = true;
                            self.turn_timer_accumulator = Some(dest_op);
                        }
                    }
                    // network_waiting_for_turns = 1 (stall flag)
                    if ctrl.resolve(val).if_constant() == Some(1) &&
                        self.network_waiting_for_turns.is_none()
                    {
                        self.network_waiting_for_turns = Some(ctx.memory(&dest));
                    }
                }
            }
        }
    }
}

/// Finds `recompute_turn_durations` and `turn_duration_by_speed`.
///
/// `turn_duration_by_speed` is the only `.data` array read with a non-constant index inside
/// `advance_turn_timer_and_step_network` (it tops up `turn_timer_accumulator += duration[speed]`).
/// `recompute_turn_durations` is the function called by both turn-rate command handlers that fills
/// that table as `1e6 / (speed_mult * turn_rate)` µs, clamped to a 0x3e8 (1000) floor after
/// `memset(table, 0, 0x1c)`; among the table's referrers it is the one that writes the 0x3e8 floor
/// (or memsets 0x1c) into it.
pub(crate) fn turn_durations<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    advance_turn_timer_and_step_network: E::VirtualAddress,
    process_commands_switch: &CompleteSwitch<'e>,
) -> TurnDurations<'e, E::VirtualAddress> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let bump = &actx.bump;
    let mut result = TurnDurations {
        recompute_turn_durations: None,
        turn_duration_by_speed: None,
    };

    // turn_duration_by_speed: the .data array indexed in the accumulator top-up.
    let mut reader = FindTurnDurationRead::<E> {
        binary,
        turn_duration_by_speed: None,
        phantom: Default::default(),
    };
    FuncAnalysis::new(binary, ctx, advance_turn_timer_and_step_network).analyze(&mut reader);
    let tdbs = match reader.turn_duration_by_speed {
        Some(t) => t,
        None => return result,
    };
    let tdbs_addr = match tdbs.if_constant() {
        Some(c) => c,
        None => return result,
    };
    result.turn_duration_by_speed = Some(tdbs);

    // recompute_turn_durations: a call/tail-call target of a turn-rate command handler whose own
    // body fills the table. Resolving it as a call target gives its exact entry (a global-reference
    // search instead merges it with a neighbour when recompute is only ever tail-called).
    // cmd_set_turn_rate (case 0x5f) tail-calls it; cmd_dynamic_turn_rate (case 0x66) regular-calls
    // it — the latter keeps it a shallow call target even on 64bit, where the 0x5f handler is large.
    let mut targets = bumpvec_with_capacity(0x40, bump);
    for &case_id in &[0x5fu8, 0x66] {
        let case = match process_commands_switch.branch(binary, ctx, case_id as u32) {
            Some(s) => s,
            None => continue,
        };
        let mut collector = CollectCallTailTargets::<E> {
            targets: bumpvec_with_capacity(0x10, bump),
            entry_esp: ctx.register(4),
            phantom: Default::default(),
        };
        FuncAnalysis::new(binary, ctx, case).analyze(&mut collector);
        let level1 = collector.targets;
        for &t in level1.iter() {
            if !targets.contains(&t) {
                targets.push(t);
            }
            let mut collector = CollectCallTailTargets::<E> {
                targets: bumpvec_with_capacity(0x10, bump),
                entry_esp: ctx.register(4),
                phantom: Default::default(),
            };
            FuncAnalysis::new(binary, ctx, t).analyze(&mut collector);
            for &t2 in collector.targets.iter() {
                if !targets.contains(&t2) {
                    targets.push(t2);
                }
            }
        }
    }
    for &target in targets.iter() {
        let mut analyzer = FindTurnDurationFill::<E> {
            table_addr: tdbs_addr,
            found: false,
            entry_esp: ctx.register(4),
            phantom: Default::default(),
        };
        FuncAnalysis::new(binary, ctx, target).analyze(&mut analyzer);
        if analyzer.found {
            result.recompute_turn_durations = Some(target);
            break;
        }
    }
    result
}

struct CollectCallTailTargets<'b, 'e, E: ExecutionState<'e>> {
    targets: BumpVec<'b, E::VirtualAddress>,
    entry_esp: Operand<'e>,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'b, 'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for CollectCallTailTargets<'b, 'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Some((dest, _is_tail)) = ctrl.call_or_tail_call(op, self.entry_esp) {
            if !self.targets.contains(&dest) {
                self.targets.push(dest);
            }
        }
    }
}

/// Recovers the base of the `.data` array indexed by a non-constant (the duration table).
struct FindTurnDurationRead<'e, E: ExecutionState<'e>> {
    binary: &'e scarf::BinaryFile<E::VirtualAddress>,
    turn_duration_by_speed: Option<Operand<'e>>,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

/// True if `addr` falls inside the `.data` section's virtual range (covers zero-initialized
/// globals beyond the raw file size, which `section_by_addr` does not).
fn is_data_global<'e, E: ExecutionState<'e>>(
    binary: &scarf::BinaryFile<E::VirtualAddress>,
    addr: u64,
) -> bool {
    if let Some(data) = binary.section(b".data\0\0\0") {
        let a = E::VirtualAddress::from_u64(addr);
        a >= data.virtual_address && a < data.virtual_address + data.virtual_size
    } else {
        false
    }
}

impl<'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for FindTurnDurationRead<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        let value = match *op {
            Operation::Move(_, val) => ctrl.resolve(val),
            Operation::Jump { condition, .. } => ctrl.resolve(condition),
            _ => return,
        };
        for part in value.iter() {
            if let Some(mem) = part.if_mem32() {
                let (base, offset) = mem.address();
                if base.if_constant().is_none() && !is_stack_address(base) &&
                    is_data_global::<E>(self.binary, offset)
                {
                    self.turn_duration_by_speed = Some(ctx.constant(offset));
                    ctrl.end_analysis();
                    return;
                }
            }
        }
    }
}

/// Reports whether the analyzed function fills `table_addr` (the 0x3e8 floor write or the
/// `memset(table, 0, 0x1c)`), i.e. whether it is `recompute_turn_durations`.
struct FindTurnDurationFill<'e, E: ExecutionState<'e>> {
    table_addr: u64,
    found: bool,
    entry_esp: Operand<'e>,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for FindTurnDurationFill<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Some((_, true)) = ctrl.call_or_tail_call(op, self.entry_esp) {
            ctrl.end_analysis();
            return;
        }
        match *op {
            Operation::Call(_) => {
                // memset(turn_duration_by_speed, 0, 0x1c)
                if ctrl.resolve_arg(2).if_constant() == Some(0x1c) &&
                    ctrl.resolve_arg(0).if_constant() == Some(self.table_addr)
                {
                    self.found = true;
                    ctrl.end_analysis();
                }
            }
            Operation::Move(ref dest, val) => {
                if let DestOperand::Memory(mem) = dest {
                    if mem.size == MemAccessSize::Mem32 &&
                        ctrl.resolve(val).if_constant() == Some(0x3e8)
                    {
                        // turn_duration_by_speed[i] = 0x3e8 floor. The write lands inside the
                        // 7-dword table; with a constant-folded index the array base shows up as
                        // the address offset (table_addr + i*4), so accept any write in that range.
                        let dest = ctrl.resolve_mem(mem);
                        let (_, offset) = dest.address();
                        if offset >= self.table_addr && offset < self.table_addr + 0x1c {
                            self.found = true;
                            ctrl.end_analysis();
                        }
                    }
                }
            }
            _ => (),
        }
    }
}

/// Finds `storm_receive_turns` and the three turn-throttle globals it reads.
///
/// `receive_storm_turns` calls `storm_receive_turns` with a literal `4` as its final (8th) argument.
/// Inside, the readiness pass reads:
///   storm_turn_base       : `local_turn = arg3 - storm_turn_base`
///   storm_turn_min_interval: throttled when `tick - last < storm_turn_min_interval`; also `>> 1`
///   storm_turn_lag_threshold: dropped when `tick - last >= storm_turn_lag_threshold` (paired with
///                            a `<= 0x7fffffff` non-negative guard).
pub(crate) fn storm_turn_globals<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    receive_storm_turns: E::VirtualAddress,
) -> StormTurnGlobals<'e, E::VirtualAddress> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let mut result = StormTurnGlobals {
        storm_receive_turns: None,
        storm_turn_base: None,
        storm_turn_min_interval: None,
        storm_turn_lag_threshold: None,
    };

    // storm_receive_turns: the call in receive_storm_turns whose 8th argument is the literal 4.
    let mut finder = FindStormReceiveTurns::<E> { result: None };
    FuncAnalysis::new(binary, ctx, receive_storm_turns).analyze(&mut finder);
    let storm_receive_turns = match finder.result {
        Some(s) => s,
        None => return result,
    };
    result.storm_receive_turns = Some(storm_receive_turns);

    let mut analyzer = FindStormTurnGlobals::<E> {
        result: &mut result,
        lag_diffs: bumpvec_with_capacity(4, &actx.bump),
        lag_candidates: bumpvec_with_capacity(4, &actx.bump),
    };
    FuncAnalysis::new(binary, ctx, storm_receive_turns).analyze(&mut analyzer);
    result
}

struct FindStormReceiveTurns<'e, E: ExecutionState<'e>> {
    result: Option<E::VirtualAddress>,
}

impl<'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for FindStormReceiveTurns<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        // receive_storm_turns is a thin wrapper: its first non-assertion call is
        // storm_receive_turns, whose result gates the synced player-leave pass. (Some builds emit
        // a debug assert call first.)
        if let Operation::Call(dest) = *op {
            if seems_assertion_call(ctrl) {
                return;
            }
            if let Some(dest) = ctrl.resolve_va(dest) {
                self.result = Some(dest);
                ctrl.end_analysis();
            }
        }
    }
}

struct FindStormTurnGlobals<'a, 'b, 'e, E: ExecutionState<'e>> {
    result: &'a mut StormTurnGlobals<'e, E::VirtualAddress>,
    // `diff` operands seen in a `diff > 0x7fffffff` non-negative guard
    lag_diffs: BumpVec<'b, Operand<'e>>,
    // (global, diff) seen in a `Mem32[global] > diff` throttle/lag comparison
    lag_candidates: BumpVec<'b, (Operand<'e>, Operand<'e>)>,
}

impl<'a, 'b, 'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for
    FindStormTurnGlobals<'a, 'b, 'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match *op {
            Operation::Move(_, val) => {
                let val = ctrl.resolve(val);
                // storm_turn_base: local_turn = arg - storm_turn_base (the only global subtracted)
                if self.result.storm_turn_base.is_none() {
                    if let Some((_, r)) = val.if_arithmetic_sub() {
                        if r.if_mem32().filter(|m| m.is_global()).is_some() {
                            self.result.storm_turn_base = Some(r);
                        }
                    }
                }
                // storm_turn_min_interval: storm_turn_min_interval >> 1 (the half-interval)
                if self.result.storm_turn_min_interval.is_none() {
                    let min_interval = val.iter().find_map(|x| {
                        x.if_arithmetic_rsh_const(1)
                            .filter(|inner| {
                                inner.if_mem32().filter(|m| m.is_global()).is_some()
                            })
                    });
                    if let Some(min_interval) = min_interval {
                        self.result.storm_turn_min_interval = Some(min_interval);
                    }
                }
            }
            Operation::Jump { condition, .. } => {
                // storm_turn_lag_threshold: the global G in `G > diff` where the same `diff` is also
                // bounds-checked `diff > 0x7fffffff`. The two comparisons are separate jumps.
                if self.result.storm_turn_lag_threshold.is_none() {
                    let condition = ctrl.resolve(condition);
                    if let Some((l, r)) = condition.if_arithmetic(ArithOpType::GreaterThan) {
                        if r.if_constant() == Some(0x7fff_ffff) {
                            if let Some((g, _)) =
                                self.lag_candidates.iter().copied().find(|&(_, d)| d == l)
                            {
                                self.result.storm_turn_lag_threshold = Some(g);
                            } else {
                                self.lag_diffs.push(l);
                            }
                        } else if l.if_mem32().filter(|m| m.is_global()).is_some() {
                            if self.lag_diffs.contains(&r) {
                                self.result.storm_turn_lag_threshold = Some(l);
                            } else {
                                self.lag_candidates.push((l, r));
                            }
                        }
                    }
                }
            }
            _ => (),
        }
        if self.result.storm_turn_base.is_some() &&
            self.result.storm_turn_min_interval.is_some() &&
            self.result.storm_turn_lag_threshold.is_some()
        {
            ctrl.end_analysis();
        }
    }
}

/// Finds `apply_pending_player_leaves`.
///
/// `receive_storm_turns`, on a successful receive, opens the synced-RNG window and runs the leave
/// pass:
///   orig = set_rng_enable(1);
///   apply_pending_player_leaves();
///   set_rng_enable(orig);
/// So it is the call immediately after the `set_rng_enable(1)` call (the only call there taking a
/// literal 1), which is a version-stable position.
pub(crate) fn apply_pending_player_leaves<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    receive_storm_turns: E::VirtualAddress,
) -> Option<E::VirtualAddress> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let mut result = None;
    let mut analyzer = FindApplyPendingLeaves::<E> {
        result: &mut result,
        after_rng_enable: false,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, receive_storm_turns);
    analysis.analyze(&mut analyzer);
    result
}

struct FindApplyPendingLeaves<'a, 'e, E: ExecutionState<'e>> {
    result: &'a mut Option<E::VirtualAddress>,
    after_rng_enable: bool,
}

impl<'a, 'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for FindApplyPendingLeaves<'a, 'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Call(dest) = *op {
            if self.after_rng_enable {
                // The call right after set_rng_enable(1); set_rng_enable(orig) follows it.
                *self.result = ctrl.resolve_va(dest);
                ctrl.end_analysis();
            } else if ctrl.resolve_arg(0).if_constant() == Some(1) {
                self.after_rng_enable = true;
            }
        }
    }
}

/// Finds `pending_leave_reason`, int32[0xc] indexed by storm player id; a nonzero value is the
/// server-coordinated leave/drop reason applied (and cleared) on the next synced turn.
///
/// `apply_pending_player_leaves` either loops over the slots calling
/// `apply_player_leave_if_pending(&pending_leave_reason[i], player_id)`, so on the first
/// iteration (i = 0, player_id = 0) arg1 resolves to the array base constant, or (some 32bit
/// builds) has the loops factored into helper calls taking the array base in ecx, or has
/// everything inlined, in which case the base is found from the pending_leave_reason[0] == 0
/// slot check instead.
pub(crate) fn pending_leave_reason<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    apply_pending_player_leaves: E::VirtualAddress,
) -> Option<Operand<'e>> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let mut result = None;
    let mut analyzer = FindPendingLeaveReason::<E> {
        result: &mut result,
        phantom: Default::default(),
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, apply_pending_player_leaves);
    analysis.analyze(&mut analyzer);
    result
}

struct FindPendingLeaveReason<'a, 'e, E: ExecutionState<'e>> {
    result: &'a mut Option<Operand<'e>>,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'a, 'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for FindPendingLeaveReason<'a, 'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Call(..) = *op {
            let arg1 = ctrl.resolve_arg(0);
            let base = if arg1.if_constant().is_some() && is_global(arg1) &&
                ctrl.resolve_arg(1).if_constant() == Some(0)
            {
                Some(arg1)
            } else {
                // Some 32bit builds factor the loops into one or two helper calls taking
                // the array base in ecx instead. (The inline shape has a stack local in ecx
                // at the call, so this doesn't misfire there.)
                Some(ctrl.resolve_register(1))
                    .filter(|&x| x.if_constant().is_some() && is_global(x))
            };
            if let Some(base) = base {
                *self.result = Some(base);
                ctrl.end_analysis();
            }
        } else if let Operation::Jump { condition, .. } = *op {
            // Other builds inline everything; the first slot check
            // pending_leave_reason[0] == 0 is then the first Mem32 jump, reached with i = 0
            // before any call. (The is_multiplayer check before it is a Mem8 compare.)
            let condition = ctrl.resolve(condition);
            let base = condition.if_arithmetic_eq_neq_zero(ctrl.ctx())
                .and_then(|x| x.0.if_mem32()?.if_constant_address())
                .map(|x| ctrl.ctx().constant(x))
                .filter(|&x| is_global(x));
            if let Some(base) = base {
                *self.result = Some(base);
                ctrl.end_analysis();
            }
        }
    }
}

pub(crate) fn analyze_process_fn_switch<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    func: E::VirtualAddress,
) -> Option<CompleteSwitch<'e>> {
    let binary = actx.binary;
    let ctx = actx.ctx;

    // Set arg3 to 1; for process_commands skips over replay command switch,
    // process_lobby_commands doesn't care
    let mut exec_state = E::initial_state(ctx, binary);
    exec_state.move_to(
        &DestOperand::from_oper(actx.arg_cache.on_entry(2)),
        ctx.const_1(),
    );
    let mut analysis =
        FuncAnalysis::custom_state(binary, ctx, func, exec_state, Default::default());
    let mut analyzer = AnalyzeFirstSwitch::<E> {
        result: None,
        phantom: Default::default(),
        first_branch: true,
    };
    analysis.analyze(&mut analyzer);
    analyzer.result
}

struct AnalyzeFirstSwitch<'e, E: ExecutionState<'e>> {
    result: Option<CompleteSwitch<'e>>,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
    first_branch: bool,
}

impl<'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for AnalyzeFirstSwitch<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if E::VirtualAddress::SIZE == 8 {
            // Skip over 64bit stack_probe to keep rax same as the probe length.
            // arguments would be spilled to unreachable stack otherwise.
            if self.first_branch {
                if let Operation::Jump { .. } = *op {
                    self.first_branch = false;
                } else if let Operation::Call(..) = *op {
                    self.first_branch = false;
                    if ctrl.check_stack_probe() {
                        return;
                    }
                }
            }
        }
        ctrl.aliasing_memory_fix(op);
        if let Operation::Jump { to, .. } = *op {
            let to = ctrl.resolve(to);
            if to.if_constant().is_none() {
                let ctx = ctrl.ctx();
                let exec_state = ctrl.exec_state();
                self.result = CompleteSwitch::new(to, ctx, exec_state);
                ctrl.end_analysis();
            }
        } else {
            // Skip past sometimes occuring `stack_frame | 0` messing up things
            if E::VirtualAddress::SIZE == 4 {
                if let Operation::Move(_, value) = *op {
                    let value = ctrl.resolve(value);
                    let ctx = ctrl.ctx();
                    let skip = value.if_arithmetic_and()
                        .and_then(|(l, r)| {
                            r.if_constant().filter(|&x| x.wrapping_add(1) & x == 0)?;
                            let (l, r) = l
                                .if_arithmetic_rsh_const(8)
                                .unwrap_or(l)
                                .if_arithmetic_sub()?;
                            r.if_constant()?;
                            if l != ctx.register(4) {
                                None
                            } else {
                                Some(())
                            }
                        })
                        .is_some();
                    if skip {
                        ctrl.skip_operation();
                    }
                }
            }
        }
    }
}

pub(crate) fn command_user<'e, E: ExecutionState<'e>>(
    analysis: &AnalysisCtx<'e, E>,
    game: Operand<'e>,
    process_commands_switch: &CompleteSwitch<'e>,
) -> Option<Operand<'e>> {
    let binary = analysis.binary;
    let ctx = analysis.ctx;

    let command_ally = process_commands_switch.branch(binary, ctx, 0xe)?;
    let mut analysis = FuncAnalysis::new(binary, ctx, command_ally);
    let mut analyzer = CommandUserAnalyzer::<E> {
        result: None,
        inlining: false,
        game,
        phantom: Default::default(),
    };
    analysis.analyze(&mut analyzer);
    analyzer.result
}

struct CommandUserAnalyzer<'e, E: ExecutionState<'e>> {
    result: Option<Operand<'e>>,
    inlining: bool,
    game: Operand<'e>,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for CommandUserAnalyzer<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match *op {
            Operation::Call(dest) => {
                if !self.inlining {
                    if let Some(dest) = ctrl.resolve(dest).if_constant() {
                        let dest = E::VirtualAddress::from_u64(dest);
                        self.inlining = true;
                        ctrl.analyze_with_current_state(self, dest);
                        self.inlining = false;
                        if !crate::test_assertions() && self.result.is_some() {
                            ctrl.end_analysis();
                        }
                    }
                }
            }
            Operation::Move(ref dest, _) => {
                if let DestOperand::Memory(mem) = dest {
                    if mem.size == MemAccessSize::Mem8 {
                        // The alliance command writes bytes to game + e544 + x * 0xc
                        let (base, offset) = ctrl.resolve_mem(mem).address();
                        if offset == 0xe544 {
                            let command_user = base.if_arithmetic_add()
                                .and_if_either_other(|x| x == self.game)
                                .and_then(|other| other.if_arithmetic_mul_const(0xc));
                            if single_result_assign(command_user, &mut self.result) {
                                ctrl.end_analysis();
                            }
                        }
                    }
                }
            }
            Operation::Jump { to, .. } => {
                if !self.inlining {
                    // Don't follow through the switch loop
                    if to.if_constant().is_none() {
                        ctrl.end_branch();
                    }
                }
            }
            _ => (),
        }
    }
}

pub(crate) struct AllianceGate<'e, Va: VirtualAddressTrait> {
    pub alliances_allowed: Option<Va>,
    pub matchmaker_session_count: Option<Operand<'e>>,
    pub matchmaker_string: Option<Operand<'e>>,
}

// alliances_allowed() is the SC:R matchmaking diplomacy gate: `bool __cdecl`, reads only globals,
// returning 1 only when four conditions all hold (each failure jumps to a shared
// `xor eax,eax; ret`):
//   1. game_data.template.allies_enabled  (Mem8[game_data + 0x7c]) == 1
//   2. game_data.template.tournament_mode (Mem8[game_data + 0x7f]) == 0
//   3. matchmaker_session_count (signed Mem32 refcount) <= 0
//   4. is_matchmaker_string_set() == 0   (a real call; returns Mem[matchmaker_string.length] != 0)
// It is called near the top of the process_commands case 0xe handler (cmd_alliance), guarding an
// early `if (!alliances_allowed()) return;`. switch.branch(0xe) may land directly in cmd_alliance
// or in a stub that first `call`s it, so we descend through calls (depth <= 2) and verify each
// call target structurally (condition 1's game_data+0x7c read + condition 3's dword global compare
// + the single call) rather than assuming a fixed call position.
//
// matchmaker_session_count is grabbed straight from condition 3's signed `Mem32 > 0` compare (the
// only dword global compare in the body). matchmaker_string is the BwString whose length field
// condition 4's callee reads: BwString is { char* ptr; usize length; usize capacity; .. } so the
// struct base is (length_field_addr - pointer_width). 0x7c/0x7f are serialized BwGameTemplate
// file-format offsets, identical on 32/64-bit.
pub(crate) fn alliances_allowed<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    process_commands_switch: &CompleteSwitch<'e>,
    game_data: Operand<'e>,
) -> AllianceGate<'e, E::VirtualAddress> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let mut result = AllianceGate {
        alliances_allowed: None,
        matchmaker_session_count: None,
        matchmaker_string: None,
    };
    let Some(branch) = process_commands_switch.branch(binary, ctx, 0xe) else {
        return result;
    };
    let mut analyzer = FindAlliancesAllowed::<E> {
        actx,
        alliances_allowed: None,
        session_count: None,
        string_leaf: None,
        game_data,
        inline_depth: 0,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, branch);
    analysis.analyze(&mut analyzer);
    let Some(func) = analyzer.alliances_allowed else {
        return result;
    };
    result.alliances_allowed = Some(func);
    result.matchmaker_session_count = analyzer.session_count;
    if let Some(leaf) = analyzer.string_leaf {
        // is_matchmaker_string_set reads the BwString length field; expose the struct base.
        let mut analyzer = FindMatchmakerString::<E> {
            result: None,
            phantom: Default::default(),
        };
        let mut analysis = FuncAnalysis::new(binary, ctx, leaf);
        analysis.analyze(&mut analyzer);
        result.matchmaker_string = analyzer.result;
    }
    result
}

// Verify `func` is alliances_allowed by its condition 1 + 3 + 4 signature; on success return
// (matchmaker_session_count, is_matchmaker_string_set). Uses a plain (non-inlining) pass so the
// cost of rejecting a non-matching candidate is bounded to that single function body.
fn check_alliances_allowed<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    func: E::VirtualAddress,
    game_data: Operand<'e>,
) -> Option<(Operand<'e>, E::VirtualAddress)> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let mut analyzer = CheckAlliancesAllowed::<E> {
        game_data,
        allies_enabled_seen: false,
        session_count: None,
        call: None,
        phantom: Default::default(),
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, func);
    analysis.analyze(&mut analyzer);
    if analyzer.allies_enabled_seen {
        if let (Some(session), Some(call)) = (analyzer.session_count, analyzer.call) {
            return Some((session, call));
        }
    }
    None
}

struct FindAlliancesAllowed<'a, 'e, E: ExecutionState<'e>> {
    actx: &'a AnalysisCtx<'e, E>,
    alliances_allowed: Option<E::VirtualAddress>,
    session_count: Option<Operand<'e>>,
    string_leaf: Option<E::VirtualAddress>,
    game_data: Operand<'e>,
    inline_depth: u8,
}

impl<'a, 'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for FindAlliancesAllowed<'a, 'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match *op {
            Operation::Call(dest) => {
                let Some(dest) = ctrl.resolve_va(dest) else {
                    return;
                };
                if let Some((session, leaf)) =
                    check_alliances_allowed(self.actx, dest, self.game_data)
                {
                    self.alliances_allowed = Some(dest);
                    self.session_count = Some(session);
                    self.string_leaf = Some(leaf);
                    ctrl.end_analysis();
                    return;
                }
                if self.inline_depth < 2 {
                    self.inline_depth += 1;
                    ctrl.analyze_with_current_state(self, dest);
                    self.inline_depth -= 1;
                    if self.alliances_allowed.is_some() {
                        ctrl.end_analysis();
                    }
                }
            }
            Operation::Jump { to, .. } => {
                // Don't follow the switch dispatch loop back on itself at the top level.
                if self.inline_depth == 0 && to.if_constant().is_none() {
                    ctrl.end_branch();
                }
            }
            _ => (),
        }
    }
}

struct CheckAlliancesAllowed<'e, E: ExecutionState<'e>> {
    game_data: Operand<'e>,
    allies_enabled_seen: bool,
    session_count: Option<Operand<'e>>,
    call: Option<E::VirtualAddress>,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for CheckAlliancesAllowed<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match *op {
            Operation::Jump { condition, .. } => {
                let condition = ctrl.resolve(condition);
                let ctx = ctrl.ctx();
                if !self.allies_enabled_seen {
                    // Condition 1: cmp byte [game_data + 0x7c], 1
                    let target = ctx.add_const(self.game_data, 0x7c);
                    let seen = condition.iter().any(|part| {
                        part.if_mem8().map(|m| m.address_op(ctx) == target).unwrap_or(false)
                    });
                    if seen {
                        self.allies_enabled_seen = true;
                    }
                }
                if self.session_count.is_none() {
                    // Condition 3 is the signed `matchmaker_session_count <= 0`; scarf lowers the
                    // signed dword compare to `(Mem32[g] == 0) | (Mem8[g + 3] & 0x80)`, so the
                    // refcount global is the only Mem32 constant-global read in the body's
                    // conditions (conditions 1/2 are Mem8, condition 4 is the call result).
                    let session = condition.iter().find_map(|part| {
                        let mem = part.if_mem32()?;
                        mem.if_constant_address().map(|_| mem)
                    });
                    if let Some(mem) = session {
                        self.session_count = Some(ctx.memory(&mem));
                    }
                }
            }
            Operation::Call(dest) => {
                // Condition 4's is_matchmaker_string_set is the function's single call.
                if self.call.is_none() {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        self.call = Some(dest);
                    }
                }
            }
            _ => (),
        }
        if self.allies_enabled_seen && self.session_count.is_some() && self.call.is_some() {
            ctrl.end_analysis();
        }
    }
}

struct FindMatchmakerString<'e, E: ExecutionState<'e>> {
    result: Option<Operand<'e>>,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for FindMatchmakerString<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        // is_matchmaker_string_set is `return Mem[matchmaker_string.length] != 0` -- catch the
        // read of that constant-global length field (in a compare or a setne value) and expose the
        // BwString base = length_addr - pointer_width (length follows the char* in the struct).
        let val = match *op {
            Operation::Jump { condition, .. } => ctrl.resolve(condition),
            Operation::Move(_, val) => ctrl.resolve(val),
            _ => return,
        };
        let word = E::VirtualAddress::SIZE as u64;
        let base = val.iter().find_map(|part| {
            let addr = part.if_memory()?.if_constant_address()?;
            addr.checked_sub(word)
        });
        if let Some(base) = base {
            self.result = Some(ctrl.ctx().constant(base));
            ctrl.end_analysis();
        }
    }
}

pub(crate) fn selections<'e, E: ExecutionState<'e>>(
    analysis: &AnalysisCtx<'e, E>,
    process_commands_switch: &CompleteSwitch<'e>,
) -> Selections<'e> {
    let binary = analysis.binary;
    let ctx = analysis.ctx;
    let bump = &analysis.bump;

    let mut result = Selections {
        selections: None,
        unique_command_user: None,
    };
    let cancel_nuke_command = process_commands_switch.branch(binary, ctx, 0x2e);
    let cancel_nuke = match cancel_nuke_command {
        Some(s) => s,
        None => return result,
    };

    let mut analysis = FuncAnalysis::new(binary, ctx, cancel_nuke);
    let mut analyzer = SelectionsAnalyzer::<E> {
        sel_state: SelectionState::Start,
        result: &mut result,
        checked_calls: bumpvec_with_capacity(8, bump),
        inline_depth: 0,
    };
    analysis.analyze(&mut analyzer);
    result
}

enum SelectionState<'e> {
    Start,
    LimitJumped(Operand<'e>),
}

struct SelectionsAnalyzer<'a, 'acx, 'e, E: ExecutionState<'e>> {
    result: &'a mut Selections<'e>,
    sel_state: SelectionState<'e>,
    checked_calls: BumpVec<'acx, E::VirtualAddress>,
    inline_depth: u8,
}

impl<'a, 'acx, 'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for
    SelectionsAnalyzer<'a, 'acx, 'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match *op {
            Operation::Call(dest) => {
                if self.inline_depth < 3 {
                    if let Some(dest) = ctrl.resolve(dest).if_constant() {
                        let dest = E::VirtualAddress::from_u64(dest);
                        if !self.checked_calls.iter().any(|&x| x == dest) {
                            self.checked_calls.push(dest);
                            self.inline_depth += 1;
                            ctrl.analyze_with_current_state(self, dest);
                            self.inline_depth -= 1;
                            if self.result.selections.is_some() && !crate::test_assertions() {
                                ctrl.end_analysis();
                            }
                        }
                    }
                }
            }
            Operation::Jump { to, condition } => {
                // Don't follow through the switch loop in process_commands
                if self.inline_depth == 0 {
                    if to.if_constant().is_none() {
                        ctrl.end_branch();
                        return;
                    }
                }
                let condition = ctrl.resolve(condition);
                if let SelectionState::Start = self.sel_state {
                    if let Some((l, r)) = condition.if_arithmetic(ArithOpType::GreaterThan) {
                        if l.if_constant() == Some(0xc) {
                            self.sel_state = SelectionState::LimitJumped(r.clone());
                        }
                    }
                } else if let SelectionState::LimitJumped(selection_pos) = self.sel_state {
                    // Check if the condition is
                    // (selections + (unique_command_user * 0xc + selection_pos) * 4) == 0
                    let ctx = ctrl.ctx();
                    let x = if_arithmetic_eq_neq(condition)
                        .filter(|x| x.1 == ctx.const_0())
                        .and_then(|x| x.0.if_memory())
                        .and_then(|mem| {
                            mem.if_add_either(ctx, |x| {
                                x.if_arithmetic_mul_const(E::VirtualAddress::SIZE.into())
                            })
                        });
                    if let Some((index, selections)) = x {
                        let unique_command_user = index.if_arithmetic_add()
                            .and_if_either_other(|x| x == selection_pos)
                            .and_then(|x| x.if_arithmetic_mul_const(0xc));
                        if let Some(unique_command_user) = unique_command_user {
                            single_result_assign(
                                Some(unique_command_user.clone()),
                                &mut self.result.unique_command_user,
                            );
                            let end = single_result_assign(
                                Some(selections.clone()),
                                &mut self.result.selections,
                            );
                            if end {
                                ctrl.end_analysis();
                            }
                        }
                    }
                }
            }
            _ => (),
        }
    }
}

pub(crate) fn is_replay<'e, E: ExecutionState<'e>>(
    analysis: &AnalysisCtx<'e, E>,
    process_commands_switch: &CompleteSwitch<'e>,
) -> Option<Operand<'e>> {
    let binary = analysis.binary;
    let ctx = analysis.ctx;
    let bump = &analysis.bump;

    let command = process_commands_switch.branch(binary, ctx, 0x5d)?;

    // The replay pause command does
    // if (is_replay) {
    //     process(cmd[1..5]);
    // }
    // Try check for that, should be fine even with inlining
    let exec_state = E::initial_state(ctx, binary);
    let state = IsReplayState {
        possible_result: None,
    };
    let state = AnalysisState::new(bump, StateEnum::IsReplay(state));
    let mut analysis = FuncAnalysis::custom_state(binary, ctx, command, exec_state, state);
    let mut analyzer = IsReplayAnalyzer::<E> {
        checked_calls: bumpvec_with_capacity(8, bump),
        result: None,
        inline_depth: 0,
    };
    analysis.analyze(&mut analyzer);
    analyzer.result
}

struct IsReplayAnalyzer<'acx, 'e, E: ExecutionState<'e>> {
    result: Option<Operand<'e>>,
    checked_calls: BumpVec<'acx, E::VirtualAddress>,
    inline_depth: u8,
}

impl<'acx, 'e: 'acx, E: ExecutionState<'e>> analysis::Analyzer<'e> for
    IsReplayAnalyzer<'acx, 'e, E>
{
    type State = AnalysisState<'acx, 'e>;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match *op {
            Operation::Call(dest) => {
                if self.inline_depth < 2 {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        if !self.checked_calls.iter().any(|&x| x == dest) {
                            self.checked_calls.push(dest);
                            self.inline_depth += 1;
                            ctrl.inline(self, dest);
                            self.inline_depth -= 1;
                            if self.result.is_some() && !crate::test_assertions() {
                                ctrl.end_analysis();
                            }
                        }
                    }
                }
            }
            Operation::Move(_, val) => {
                let possible_result = ctrl.user_state().get::<IsReplayState>().possible_result;
                if possible_result.is_some() {
                    let val = ctrl.resolve(val);
                    let is_ok = val.if_mem32_offset(1).is_some();
                    if is_ok {
                        if single_result_assign(possible_result, &mut self.result) {
                            ctrl.end_analysis();
                        }
                    }
                }
            }
            Operation::Jump { to, condition } => {
                // Don't follow through the switch loop in process_commands
                if self.inline_depth == 0 {
                    if to.if_constant().is_none() {
                        ctrl.end_branch();
                        return;
                    }
                }
                let condition = ctrl.resolve(condition);
                let ctx = ctrl.ctx();
                let other = condition.if_arithmetic_eq()
                    .filter(|x| x.1 == ctx.const_0())
                    .map(|x| x.0)
                    .filter(|&x| is_global(x));

                ctrl.user_state().set(IsReplayState {
                    possible_result: other,
                });
            }
            _ => (),
        }
    }
}

pub(crate) fn analyze_step_network<'e, E: ExecutionState<'e>>(
    analysis: &AnalysisCtx<'e, E>,
    step_network: E::VirtualAddress,
) -> StepNetwork<'e, E::VirtualAddress> {
    let mut result = StepNetwork {
        receive_storm_turns: None,
        net_player_flags: None,
        player_turns: None,
        player_turns_size: None,
        network_ready: None,
        storm_command_user: None,
        process_commands: None,
        process_lobby_commands: None,
    };
    let binary = analysis.binary;
    let ctx = analysis.ctx;
    let bump = &analysis.bump;

    let exec_state = E::initial_state(ctx, binary);
    let state = StepNetworkState {
        after_receive_storm_turns: false,
    };
    let state = AnalysisState::new(bump, StateEnum::StepNetwork(state));
    let mut analysis = FuncAnalysis::custom_state(binary, ctx, step_network, exec_state, state);
    let mut analyzer = AnalyzeStepNetwork::<E> {
        result: &mut result,
        inlining: false,
        process_command_inline_depth: 0,
        inline_limit: 0,
        storm_command_user_candidate: None,
        phantom: Default::default(),
    };
    analysis.analyze(&mut analyzer);
    result
}

struct AnalyzeStepNetwork<'a, 'acx, 'e, E: ExecutionState<'e>> {
    result: &'a mut StepNetwork<'e, E::VirtualAddress>,
    inlining: bool,
    process_command_inline_depth: u8,
    inline_limit: u8,
    storm_command_user_candidate: Option<Operand<'e>>,
    phantom: std::marker::PhantomData<&'acx ()>,
}

impl<'a, 'acx, 'e: 'acx, E: ExecutionState<'e>> analysis::Analyzer<'e> for
    AnalyzeStepNetwork<'a, 'acx, 'e, E>
{
    type State = AnalysisState<'acx, 'e>;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if self.result.network_ready.is_none() {
            if ctrl.user_state().get::<StepNetworkState>().after_receive_storm_turns {
                if let Operation::Move(ref dest, val) = *op {
                    if let DestOperand::Memory(mem) = dest {
                        let ctx = ctrl.ctx();
                        if ctrl.resolve(val) == ctx.const_1() {
                            self.result.network_ready = Some(ctx.memory(&ctrl.resolve_mem(mem)));
                        }
                    }
                } else if let Operation::Call(_) = op {
                    ctrl.user_state().set(StepNetworkState {
                        after_receive_storm_turns: false,
                    });
                }
            } else {
                if let Operation::Call(dest) = *op {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        // Check that receive_storm_turns didn't get inlined.
                        // receive_storm_turns calls storm_122 with same arguments
                        // but adds arg6 = 4.
                        let ok = Some(ctrl.resolve_arg(0))
                            .filter(|x| x.if_constant() == Some(0))
                            .map(|_| ctrl.resolve_arg(1))
                            .filter(|x| x.if_constant() == Some(0xc))
                            .map(|_| ctrl.resolve_arg(5))
                            .filter(|x| x.if_constant() != Some(0x4))
                            .is_some();
                        if ok {
                            let arg3 = ctrl.resolve_arg(2);
                            let arg4 = ctrl.resolve_arg(3);
                            let arg5 = ctrl.resolve_arg(4);
                            let ok = arg3.if_constant().is_some() &&
                                arg4.if_constant().is_some() &&
                                arg5.if_constant().is_some();
                            if ok {
                                self.result.receive_storm_turns = Some(dest);
                                self.result.player_turns = Some(arg3);
                                self.result.player_turns_size = Some(arg4);
                                self.result.net_player_flags = Some(arg5);
                                ctrl.user_state().set(StepNetworkState {
                                    after_receive_storm_turns: true,
                                });
                                return;
                            }
                        }
                        if !self.inlining {
                            self.inlining = true;
                            ctrl.analyze_with_current_state(self, dest);
                            self.inlining = false;
                        }
                    }
                }
            }
        } else {
            let ctx = ctrl.ctx();
            let is_process_lobby_commands = self.result.process_commands.is_some();
            if !self.inlining {
                if let Operation::Call(dest) = *op {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        // process_commands(player_turns[7], turns_size[7], 0)
                        // process_lobby_commands(player_turns[7], turns_size[7], 7)
                        let ok =
                            ctrl.resolve_arg(0).if_memory()
                                .filter(|&x| {
                                    x.size == E::WORD_SIZE &&
                                        Some(ctx.mem_sub_const_op(
                                            &x,
                                            7 * E::VirtualAddress::SIZE as u64,
                                        )) == self.result.player_turns
                                })
                                .and_then(|_| ctrl.resolve_arg(1).if_mem32())
                                .filter(|&x| {
                                    Some(ctx.mem_sub_const_op(x, 7 * 4)) ==
                                        self.result.player_turns_size
                                })
                                .filter(|_| {
                                    let cmp = match is_process_lobby_commands {
                                        true => 7,
                                        false => 0,
                                    };
                                    ctrl.resolve_arg(2).if_constant() == Some(cmp)
                                })
                                .is_some();
                        if ok {
                            if !is_process_lobby_commands {
                                self.result.process_commands = Some(dest);
                                self.result.storm_command_user = self.storm_command_user_candidate;
                            } else {
                                self.result.process_lobby_commands = Some(dest);
                                ctrl.end_analysis();
                            }
                        } else {
                            let should_inline = if !is_process_lobby_commands {
                                self.process_command_inline_depth < 1 &&
                                    self.storm_command_user_candidate.is_none()
                            } else {
                                // Inline if
                                //   this == player_turns, arg1(u8) == 1, arg2(u8) == 0
                                // or (depth 2)
                                //   this == player_turns, arg1(u8) == 0
                                let this_ok = Some(ctrl.resolve_register(1)) ==
                                    self.result.player_turns;
                                let arg1 = ctrl.resolve_arg_thiscall(0);
                                let arg2 = ctrl.resolve_arg_thiscall(1);
                                if this_ok {
                                    (ctx.and_const(arg1, 0xff) == ctx.const_1() &&
                                        self.process_command_inline_depth < 1 &&
                                        ctx.and_const(arg2, 0xff) == ctx.const_0()) ||
                                    (self.process_command_inline_depth < 2 &&
                                        ctx.and_const(arg1, 0xff) == ctx.const_0())
                                } else {
                                    self.process_command_inline_depth < 2 &&
                                        arg2.if_constant() == Some(7) &&
                                        Some(ctx.sub_const(
                                            arg1,
                                            7 * E::VirtualAddress::SIZE as u64,
                                        )) == self.result.player_turns
                                }
                            };
                            if should_inline {
                                self.process_command_inline_depth += 1;
                                ctrl.inline(self, dest);
                                self.process_command_inline_depth -= 1;
                                if self.result.process_lobby_commands.is_some() {
                                    ctrl.end_analysis();
                                }
                            } else {
                                // Inline for is_observer_id
                                self.inlining = true;
                                self.inline_limit = 2;
                                ctrl.inline(self, dest);
                                self.inlining = false;
                                if self.inline_limit != 0 {
                                    ctrl.skip_operation();
                                    self.inline_limit = 0;
                                }
                            }
                        }
                    }
                } else {
                    if !is_process_lobby_commands {
                        if let Operation::Move(DestOperand::Memory(ref mem), value) = *op {
                            if ctrl.resolve(value).if_constant() == Some(7) {
                                let dest = ctrl.resolve_mem(mem);
                                if dest.is_global() {
                                    self.storm_command_user_candidate = Some(ctx.memory(&dest));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

pub(crate) fn step_replay_commands<'e, E: ExecutionState<'e>>(
    analysis: &AnalysisCtx<'e, E>,
    process_commands: E::VirtualAddress,
    game: Operand<'e>,
    functions: &FunctionFinder<'_, 'e, E>,
) -> Option<E::VirtualAddress> {
    // step_replay_commands calls process_commands, and starts with comparision of global bool
    // is_ingame and frame count against replay limit.
    let binary = analysis.binary;
    let ctx = analysis.ctx;
    let funcs = functions.functions();

    let mut result = None;
    let callers = functions.find_callers(analysis, process_commands);
    for caller in callers {
        let new = entry_of_until(binary, &funcs, caller, |entry| {
            let mut analysis = FuncAnalysis::new(binary, ctx, entry);
            let mut analyzer = IsStepReplayCommands::<E> {
                result: EntryOf::Retry,
                game,
                limit: 6,
                phantom: Default::default(),
            };
            analysis.analyze(&mut analyzer);
            analyzer.result
        }).into_option_with_entry().map(|x| x.0);
        if single_result_assign(new, &mut result) {
            break;
        }
    }
    result
}

struct IsStepReplayCommands<'e, E: ExecutionState<'e>> {
    result: EntryOf<()>,
    game: Operand<'e>,
    limit: u8,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for IsStepReplayCommands<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if matches!(op, Operation::Call(..) | Operation::Jump { .. }) {
            self.limit = match self.limit.checked_sub(1) {
                Some(s) => s,
                None => {
                    ctrl.end_analysis();
                    return;
                }
            }
        }
        match *op {
            Operation::Jump { condition, .. } => {
                let condition = ctrl.resolve(condition);
                let has_frame = condition.iter_no_mem_addr()
                    .any(|x| {
                        x.if_mem32_offset(0x14c)
                            .filter(|&x| x == self.game)
                            .is_some()
                    });
                if has_frame {
                    self.result = EntryOf::Ok(());
                    ctrl.end_analysis();
                }
            }
            _ => (),
        }
    }
}

pub(crate) fn replay_data<'e, E: ExecutionState<'e>>(
    analysis: &AnalysisCtx<'e, E>,
    process_commands_switch: &CompleteSwitch<'e>,
) -> Option<Operand<'e>> {
    // process_commands calls add_to_replay_data(data, len) after its switch,
    // which immediately checks replay_data.field0 == 0
    //
    // Also command length for case 0x15 is 0xb
    let binary = analysis.binary;
    let ctx = analysis.ctx;

    let branch = process_commands_switch.branch(binary, ctx, 0x15)?;

    let mut analysis = FuncAnalysis::new(binary, ctx, branch);
    let mut analyzer = FindReplayData::<E> {
        result: None,
        limit: 6,
        inline_depth: 0,
        phantom: Default::default(),
    };
    analysis.analyze(&mut analyzer);
    analyzer.result
}

struct FindReplayData<'e, E: ExecutionState<'e>> {
    result: Option<Operand<'e>>,
    limit: u8,
    inline_depth: u8,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for FindReplayData<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        match *op {
            Operation::Call(dest) if self.inline_depth == 0 => {
                if self.limit == 0 {
                    ctrl.end_analysis();
                    return;
                }
                self.limit -= 1;
                if ctrl.resolve_arg(1).if_constant() == Some(0xb) {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        let old_limit = self.limit;
                        self.inline_depth = 1;
                        self.limit = 12;
                        ctrl.analyze_with_current_state(self, dest);
                        self.inline_depth = 0;
                        self.limit = old_limit;
                        if self.result.is_some() {
                            ctrl.end_analysis();
                        }
                    }
                }
            }
            Operation::Call(dest) if self.inline_depth == 1 => {
                // There may be an intermediate function which calls
                // replay_data->add(player?, data, len)
                if self.limit == 0 {
                    ctrl.end_analysis();
                    return;
                }
                self.limit -= 1;
                if ctrl.resolve_arg(2).if_constant() == Some(0xb) {
                    if let Some(dest) = ctrl.resolve(dest).if_constant() {
                        let dest = E::VirtualAddress::from_u64(dest);
                        self.inline_depth += 1;
                        ctrl.analyze_with_current_state(self, dest);
                        self.inline_depth -= 1;
                        if self.result.is_some() {
                            ctrl.end_analysis();
                        }
                    }
                } else {
                    ctrl.end_branch();
                }
            }
            Operation::Call(..) => {
                ctrl.end_branch();
            }
            Operation::Jump { condition, .. } if self.inline_depth != 0 => {
                if self.limit == 0 {
                    ctrl.end_analysis();
                    return;
                }
                self.limit -= 1;
                let condition = ctrl.resolve(condition);
                let result = if_arithmetic_eq_neq(condition)
                    .filter(|x| x.1 == ctx.const_0())
                    .and_then(|x| x.0.if_mem32_offset(0))
                    .filter(|x| x.if_memory().is_some());
                if result.is_some() {
                    self.result = result;
                    ctrl.end_analysis();
                }
            }
            _ => (),
        }
    }
}

pub(crate) fn analyze_step_replay_commands<'e, E: ExecutionState<'e>>(
    analysis: &AnalysisCtx<'e, E>,
    step_replay_commands: E::VirtualAddress,
) -> StepReplayCommands<'e, E::VirtualAddress> {
    let mut result = StepReplayCommands {
        replay_end: None,
        replay_header: None,
    };
    let binary = analysis.binary;
    let ctx = analysis.ctx;

    let mut analysis = FuncAnalysis::new(binary, ctx, step_replay_commands);
    let mut analyzer = AnalyzeStepReplayCommands::<E> {
        result: &mut result,
        inlining: false,
    };
    analysis.analyze(&mut analyzer);
    result
}

struct AnalyzeStepReplayCommands<'a, 'e, E: ExecutionState<'e>> {
    result: &'a mut StepReplayCommands<'e, E::VirtualAddress>,
    inlining: bool,
}

impl<'a, 'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for
    AnalyzeStepReplayCommands<'a, 'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if self.inlining {
            match *op {
                Operation::Jump { .. } | Operation::Call(..) => {
                    ctrl.end_analysis();
                    return;
                }
                _ => (),
            }
            return;
        }
        if self.result.replay_header.is_none() {
            match *op {
                Operation::Jump { condition, .. } => {
                    let condition = ctrl.resolve(condition);
                    // Signed gt
                    let result = condition.if_arithmetic_gt()
                        .and_then(|(l, _)| {
                            l.if_arithmetic_and_const(0xffff_ffff)?
                                .if_arithmetic_add_const(0x8000_0000)?
                                .if_mem32()
                        });
                    if let Some(result) = result {
                        if result.is_global() {
                            // End frame is at offset +1 of replay header
                            let ctx = ctrl.ctx();
                            self.result.replay_header =
                                Some(result.with_offset(0u64.wrapping_sub(1)).address_op(ctx));
                            let end_branch = ctrl.current_instruction_end();
                            ctrl.clear_unchecked_branches();
                            ctrl.continue_at_address(end_branch);
                        }
                    }
                }
                Operation::Call(dest) => {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        self.inlining = true;
                        ctrl.inline(self, dest);
                        ctrl.skip_operation();
                        self.inlining = false;
                    }
                }
                _ => (),
            }
        } else {
            match *op {
                Operation::Call(dest) => {
                    // Assuming that the only call after replay header frame count check
                    // is replay_end. If there's second then make result None and end.
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        if self.result.replay_end.is_none() {
                            self.result.replay_end = Some(dest);
                        } else {
                            self.result.replay_end = None;
                            ctrl.end_analysis();
                        }
                    }
                }
                _ => (),
            }
        }
    }
}

pub(crate) fn player_colors<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    process_lobby_commands_switch: &CompleteSwitch<'e>,
) -> Colors<'e> {
    let mut result = Colors {
        use_rgb: None,
        rgb_colors: None,
        disable_choice: None,
        use_map_set_rgb: None,
        game_lobby: None,
        in_lobby_or_game: None,
    };
    let binary = actx.binary;
    let ctx = actx.ctx;
    let bump = &actx.bump;

    let branch = match process_lobby_commands_switch.branch(binary, ctx, 0x69) {
        Some(s) => s,
        None => return result,
    };

    let mut analysis = FuncAnalysis::new(binary, ctx, branch);
    let mut analyzer = AnalyzePlayerColors::<E> {
        result: &mut result,
        inline_depth: 0,
        state: PlayerColorState::First,
        call_tracker: CallTracker::with_capacity(actx, 0x1000_0000, 0x20),
        jump_conditions: bumpvec_with_capacity(10, bump),
    };
    analysis.analyze(&mut analyzer);
    result
}

struct AnalyzePlayerColors<'a, 'acx, 'e, E: ExecutionState<'e>> {
    result: &'a mut Colors<'e>,
    inline_depth: u8,
    state: PlayerColorState,
    call_tracker: CallTracker<'acx, 'e, E>,
    // (branch_start, preceding condition),
    jump_conditions: BumpVec<'acx, (E::VirtualAddress, Operand<'e>)>,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum PlayerColorState {
    // Find write to any of the player color vars from command bytes
    // Keep track of the last branch condition to determine in_lobby_or_game
    First,
    // Handle rest of the color vars
    Rest,
    // Find vtable jump/call
    GameLobby,
}

impl<'a, 'acx, 'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for
    AnalyzePlayerColors<'a, 'acx, 'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let ctx = ctrl.ctx();
        match self.state {
            PlayerColorState::First | PlayerColorState::Rest => {
                if self.check_color_write(ctrl, op) {
                    ctrl.clear_unchecked_branches();
                    if self.state == PlayerColorState::First {
                        let branch_start = ctrl.branch_start();
                        if let Some(&(_, condition)) = self.jump_conditions.iter()
                            .find(|x| x.0 == branch_start)
                        {
                            let condition = self.call_tracker.resolve_calls(condition);
                            self.result.in_lobby_or_game = condition.if_arithmetic_eq_neq_zero(ctx)
                                .map(|x| x.0)
                                .filter(|&x| is_global(x));
                        }
                        self.state = PlayerColorState::Rest;
                    } else {
                        let all_done = self.result.use_rgb.is_some() &&
                            self.result.rgb_colors.is_some() &&
                            self.result.disable_choice.is_some() &&
                            self.result.use_map_set_rgb.is_some();
                        if all_done {
                            self.state = PlayerColorState::GameLobby;
                        }
                    }
                } else {
                    if let Operation::Call(dest) = *op {
                        if let Some(dest) = ctrl.resolve_va(dest) {
                            if self.inline_depth == 0 {
                                self.inline_depth += 1;
                                ctrl.analyze_with_current_state(self, dest);
                                self.inline_depth -= 1;
                                if self.result.use_rgb.is_some() {
                                    ctrl.end_analysis();
                                    return;
                                }
                            }
                            self.call_tracker.add_call(ctrl, dest);
                        }
                    } else if let Operation::Jump { condition, to } = *op {
                        if self.state == PlayerColorState::First {
                            let condition = ctrl.resolve(condition);
                            if condition.if_constant().is_none() {
                                self.jump_conditions.push(
                                    (ctrl.current_instruction_end(), condition),
                                );
                                if let Some(to) = ctrl.resolve_va(to) {
                                    self.jump_conditions.push((to, condition));
                                }
                            }
                        }
                    }
                }
            }
            PlayerColorState::GameLobby => {
                let dest = match *op {
                    Operation::Jump { to, condition } => {
                        if to.if_constant().is_none() && condition == ctx.const_1() {
                            Some(to)
                        } else {
                            None
                        }
                    }
                    Operation::Call(dest) => Some(dest),
                    _ => None,
                };
                if let Some(dest) = dest {
                    let dest = ctrl.resolve(dest);
                    if let Some(dest) = dest.if_constant() {
                        let dest = E::VirtualAddress::from_u64(dest);
                        if matches!(*op, Operation::Call(..)) {
                            if self.inline_depth < 2 {
                                self.inline_depth += 1;
                                ctrl.analyze_with_current_state(self, dest);
                                self.inline_depth -= 1;
                                if self.result.game_lobby.is_some() {
                                    ctrl.end_analysis();
                                    return;
                                }
                            }
                            self.call_tracker.add_call(ctrl, dest);
                        }
                    } else {
                        if let Some(mem) = ctrl.if_mem_word(dest) {
                            let (base, _) = mem.address();
                            let this = ctrl.resolve_register(1);
                            if ctrl.if_mem_word(base).map(|x| x.address()) == Some((this, 0)) {
                                let resolved = self.call_tracker.resolve_calls(this);
                                if is_global(resolved) {
                                    self.result.game_lobby = Some(resolved);
                                }
                            }
                        }
                    }
                }
            }
        }
        if let Operation::Jump { to, .. } = *op {
            if to.if_constant().is_none() {
                // Assuming switch jump
                ctrl.end_branch();
            }
        }
    }
}

impl<'a, 'acx, 'e, E: ExecutionState<'e>> AnalyzePlayerColors<'a, 'acx, 'e, E> {
    fn check_color_write(
        &mut self,
        ctrl: &mut Control<'e, '_, '_, Self>,
        op: &Operation<'e>,
    ) -> bool {
        match *op {
            Operation::Call(..) => {
                // check memcpy calls
                let arg3 = ctrl.resolve_arg(2);
                if let Some(len) = arg3.if_constant() {
                    if len == 8 || len == 0x80 {
                        let arg2 = ctrl.resolve_arg(1);
                        let arg2_offset = arg2.if_arithmetic_add()
                            .and_then(|(_l, r)| r.if_constant());
                        if let Some(off) = arg2_offset {
                            let out = if off == 0x2 && len == 8 {
                                &mut self.result.use_map_set_rgb
                            } else if off == 0xa && len == 8 {
                                &mut self.result.disable_choice
                            } else if off == 0x1a && len == 0x80 {
                                &mut self.result.rgb_colors
                            } else {
                                return false;
                            };
                            let arg1 = ctrl.resolve_arg(0);
                            if is_global(arg1) {
                                *out = Some(arg1);
                                return true;
                            }
                        }
                    }
                }
                false
            }
            Operation::Move(DestOperand::Memory(ref dest), value)
                if dest.size == MemAccessSize::Mem8 =>
            {
                let value = ctrl.resolve(value);
                if value.if_mem8_offset(1).is_some() {
                    let dest = ctrl.resolve_mem(dest);
                    if dest.is_global() {
                        let ctx = ctrl.ctx();
                        self.result.use_rgb = Some(ctx.memory(&dest));
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }
}

pub(crate) fn cloak<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    process_commands: E::VirtualAddress,
    process_commands_switch: &CompleteSwitch<'e>,
) -> Cloak<E::VirtualAddress> {

    let binary = actx.binary;
    let ctx = actx.ctx;

    // inline once to command_cloak(data), which should call
    // check_tech_use_requirements(), check retval == 1, and then there call start_cloaking
    // First branch in start_cloaking checks unit flag 0x100
    let mut result = Cloak {
        start_cloaking: None,
    };
    let branch = match process_commands_switch.branch(binary, ctx, 0x21) {
        Some(s) => s,
        None => return result,
    };

    let mut analyzer = CloakAnalyzer::<E> {
        state: CloakState::BeforeSwitch,
        inline_depth: 0,
        branch,
        result: &mut result,
        call_tracker: CallTracker::with_capacity(actx, 0, 0x20),
        arg_cache: &actx.arg_cache,
    };
    let mut exec_state = E::initial_state(ctx, binary);
    // Set arg3 to 1 so the replay-specific switch will be skipped
    exec_state.move_resolved(
        &DestOperand::from_oper(actx.arg_cache.on_entry(2)),
        ctx.const_1(),
    );
    let mut analysis =
        FuncAnalysis::custom_state(binary, ctx, process_commands, exec_state, Default::default());
    analysis.analyze(&mut analyzer);
    result
}

struct CloakAnalyzer<'a, 'acx, 'e, E: ExecutionState<'e>> {
    state: CloakState,
    inline_depth: u8,
    result: &'a mut Cloak<E::VirtualAddress>,
    branch: E::VirtualAddress,
    call_tracker: CallTracker<'acx, 'e, E>,
    arg_cache: &'a ArgCache<'e, E>,
}

enum CloakState {
    BeforeSwitch,
    TechUseRetVal,
    FindStartCloaking,
    VerifyStartCloaking,
}

impl<'a, 'acx, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for CloakAnalyzer<'a, 'acx, 'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match self.state {
            CloakState::BeforeSwitch => {
                if let Operation::Jump { to, .. } = *op {
                    if to.if_constant().is_none() {
                        self.state = CloakState::TechUseRetVal;
                        ctrl.clear_all_branches();
                        ctrl.continue_at_address(self.branch);
                    }
                } else if let Operation::Call(..) = *op {
                    ctrl.check_stack_probe();
                }
            }
            CloakState::TechUseRetVal => {
                if let Operation::Jump { condition, to } = *op {
                    if to.if_constant().is_none() {
                        // Switch again
                        ctrl.end_analysis();
                        return;
                    }
                    let condition = ctrl.resolve(condition);
                    let ctx = ctrl.ctx();
                    if let Some((l, r, eq)) = condition.if_arithmetic_eq_neq() {
                        if r == ctx.const_1() && l.unwrap_and_mask().if_custom().is_some() {
                            self.state = CloakState::FindStartCloaking;
                            ctrl.clear_unchecked_branches();
                            ctrl.continue_at_eq_address(eq, to);
                        }
                    }
                } else if let Operation::Call(dest) = *op {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        if self.inline_depth == 0 {
                            let arg1 = ctrl.resolve_arg(0);
                            if arg1 == self.arg_cache.on_entry(0) {
                                self.inline_depth = 1;
                                ctrl.analyze_with_current_state(self, dest);
                                self.inline_depth = 0;
                                ctrl.end_analysis();
                            }
                        }
                        self.call_tracker.add_call(ctrl, dest);
                    }
                }
            }
            CloakState::FindStartCloaking => {
                if let Operation::Jump { .. } = *op {
                    ctrl.end_analysis();
                } else if let Operation::Call(dest) = *op {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        self.state = CloakState::VerifyStartCloaking;
                        ctrl.analyze_with_current_state(self, dest);
                        if self.result.start_cloaking.is_some() {
                            self.result.start_cloaking = Some(dest);
                            ctrl.end_analysis();
                        } else {
                            self.state = CloakState::FindStartCloaking;
                        }
                    }
                }
            }
            CloakState::VerifyStartCloaking => {
                if let Operation::Jump { condition, .. } = *op {
                    let condition = ctrl.resolve(condition);
                    let condition = self.call_tracker.resolve_calls(condition);
                    let ok = condition.if_arithmetic_and_const(0x1)
                        .and_then(|x| x.if_mem8_offset(E::struct_layouts().unit_flags() + 1))
                        .is_some();
                    if ok {
                        self.result.start_cloaking = Some(E::VirtualAddress::from_u64(0));
                    }
                    ctrl.end_analysis();
                } else if let Operation::Call(dest) = *op {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        self.call_tracker.add_call(ctrl, dest);
                    }
                }
            }
        }
    }
}

pub(crate) fn morph<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    process_commands: E::VirtualAddress,
    process_commands_switch: &CompleteSwitch<'e>,
) -> Morph<E::VirtualAddress> {

    let binary = actx.binary;
    let ctx = actx.ctx;

    // Should be prepare_build_unit(this = _, a1 = Mem16[command_data + 1])
    let mut result = Morph {
        prepare_build_unit: None,
    };
    let branch = match process_commands_switch.branch(binary, ctx, 0x23) {
        Some(s) => s,
        None => return result,
    };

    let mut analyzer = MorphAnalyzer::<E> {
        state: MorphState::BeforeSwitch,
        inline_depth: 0,
        branch,
        result: &mut result,
        arg_cache: &actx.arg_cache,
    };
    let mut exec_state = E::initial_state(ctx, binary);
    // Set arg3 to 1 so the replay-specific switch will be skipped
    exec_state.move_resolved(
        &DestOperand::from_oper(actx.arg_cache.on_entry(2)),
        ctx.const_1(),
    );
    let mut analysis =
        FuncAnalysis::custom_state(binary, ctx, process_commands, exec_state, Default::default());
    analysis.analyze(&mut analyzer);
    result
}

struct MorphAnalyzer<'a, 'e, E: ExecutionState<'e>> {
    state: MorphState,
    inline_depth: u8,
    result: &'a mut Morph<E::VirtualAddress>,
    branch: E::VirtualAddress,
    arg_cache: &'a ArgCache<'e, E>,
}

enum MorphState {
    BeforeSwitch,
    OrderJump,
    PrepareBuildUnit,
}

impl<'a, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for MorphAnalyzer<'a, 'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match self.state {
            MorphState::BeforeSwitch => {
                if let Operation::Jump { to, .. } = *op {
                    if to.if_constant().is_none() {
                        self.state = MorphState::OrderJump;
                        ctrl.clear_all_branches();
                        ctrl.continue_at_address(self.branch);
                    }
                } else if let Operation::Call(..) = *op {
                    ctrl.check_stack_probe();
                }
            }
            MorphState::OrderJump => {
                if let Operation::Call(dest) = *op {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        if self.inline_depth == 0 {
                            let arg1 = ctrl.resolve_arg(0);
                            if arg1 == self.arg_cache.on_entry(0) {
                                self.inline_depth = 1;
                                ctrl.analyze_with_current_state(self, dest);
                                self.inline_depth = 0;
                                ctrl.end_analysis();
                            }
                        }
                    }
                } else if let Operation::Jump { condition, to } = *op {
                    let condition = ctrl.resolve(condition);
                    if let Some((_, r, eq)) = condition.if_arithmetic_eq_neq() {
                        if r.if_constant() == Some(0x2a) {
                            self.state = MorphState::PrepareBuildUnit;
                            ctrl.clear_unchecked_branches();
                            ctrl.continue_at_neq_address(eq, to);
                        }
                    }
                }
            }
            MorphState::PrepareBuildUnit => {
                if let Operation::Call(dest) = *op {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        let a1 = ctrl.resolve_arg_thiscall(0);
                        let ok = a1.if_mem16_offset(1) == Some(self.arg_cache.on_entry(0));
                        if ok {
                            self.result.prepare_build_unit = Some(dest);
                            ctrl.end_analysis();
                        }
                    }
                }
            }
        }
    }
}

/// Finds `check_order_requirements(order_id, player, unit)` and
/// `check_tech_use_requirements(tech_id, player, unit)`, which return 1 when `player`
/// may make `unit` use the order / tech.
///
/// The stop command (0x1a) loops through the command user's selection and calls
/// `check_order_requirements(1 (Stop), command_user, unit)` for each unit, issuing the
/// order only if it returned 1. The burrow command (0x2c) does the same with
/// `check_tech_use_requirements(0xb (Burrowing), command_user, unit)`.
/// Both functions end by passing their dat requirements to `check_dat_requirements`,
/// which is required from the called function to tell it apart from any other function
/// called like that.
///
/// The unit passed to `check_order_requirements` by the stop command is the return value
/// of `next_command_selected_unit`, or of a function that sets the selection position
/// to 0 and tail calls `next_command_selected_unit`. `selections` is
/// (`selections`, `unique_command_user`), which are used to verify that function.
pub(crate) fn command_requirement_checks<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    process_commands: E::VirtualAddress,
    process_commands_switch: &CompleteSwitch<'e>,
    command_user: Operand<'e>,
    check_dat_requirements: E::VirtualAddress,
    selections: Option<(Operand<'e>, Operand<'e>)>,
) -> CommandRequirementChecks<E::VirtualAddress> {
    let find = |command_id, first_arg| {
        find_command_requirement_check(
            actx,
            process_commands,
            process_commands_switch,
            command_user,
            check_dat_requirements,
            command_id,
            first_arg,
        )
    };
    let (check_order_requirements, stop_unit_source) = find(0x1a, 0x1);
    let (check_tech_use_requirements, _) = find(0x2c, 0xb);
    let next_command_selected_unit = stop_unit_source.zip(selections)
        .and_then(|(func, (selections, unique_command_user))| {
            next_command_selected_unit(actx, func, selections, unique_command_user)
        });
    CommandRequirementChecks {
        check_order_requirements,
        check_tech_use_requirements,
        next_command_selected_unit,
    }
}

/// Returns (requirement check function, function whose return value was passed to it
/// as the unit).
fn find_command_requirement_check<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    process_commands: E::VirtualAddress,
    process_commands_switch: &CompleteSwitch<'e>,
    command_user: Operand<'e>,
    check_dat_requirements: E::VirtualAddress,
    command_id: u32,
    first_arg: u64,
) -> (Option<E::VirtualAddress>, Option<E::VirtualAddress>) {
    let binary = actx.binary;
    let ctx = actx.ctx;

    let Some(branch) = process_commands_switch.branch(binary, ctx, command_id) else {
        return (None, None);
    };
    let mut analyzer = CommandRequirementCheckAnalyzer::<E> {
        result: None,
        unit_source: None,
        before_switch: true,
        inline_depth: 0,
        branch,
        first_arg,
        command_user,
        check_dat_requirements,
        candidate: None,
        arg_cache: &actx.arg_cache,
        // Custom(0) is the return value of the requirement check candidate
        call_tracker: CallTracker::with_capacity(actx, 1, 16),
    };
    let mut exec_state = E::initial_state(ctx, binary);
    // Set arg3 to 1 so the replay-specific switch will be skipped
    exec_state.move_resolved(
        &DestOperand::from_oper(actx.arg_cache.on_entry(2)),
        ctx.const_1(),
    );
    let mut analysis =
        FuncAnalysis::custom_state(binary, ctx, process_commands, exec_state, Default::default());
    analysis.analyze(&mut analyzer);
    (analyzer.result, analyzer.unit_source)
}

struct CommandRequirementCheckAnalyzer<'a, 'e, E: ExecutionState<'e>> {
    result: Option<E::VirtualAddress>,
    unit_source: Option<E::VirtualAddress>,
    before_switch: bool,
    inline_depth: u8,
    branch: E::VirtualAddress,
    first_arg: u64,
    command_user: Operand<'e>,
    check_dat_requirements: E::VirtualAddress,
    /// Function whose return value is `Custom(0)`, until the next jump,
    /// and the function whose return value was passed to it as the unit.
    candidate: Option<(E::VirtualAddress, Option<E::VirtualAddress>)>,
    arg_cache: &'a ArgCache<'e, E>,
    call_tracker: CallTracker<'a, 'e, E>,
}

impl<'a, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for
    CommandRequirementCheckAnalyzer<'a, 'e, E>
{
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if self.before_switch {
            if let Operation::Jump { to, .. } = *op {
                if to.if_constant().is_none() {
                    self.before_switch = false;
                    ctrl.clear_all_branches();
                    ctrl.continue_at_address(self.branch);
                }
            } else if let Operation::Call(..) = *op {
                ctrl.check_stack_probe();
            }
            return;
        }
        match *op {
            Operation::Call(dest) => {
                self.candidate = None;
                let Some(dest) = ctrl.resolve_va(dest) else { return };
                let ctx = ctrl.ctx();
                let arg1 = ctrl.resolve_arg_u16(0);
                if arg1.if_constant() == Some(self.first_arg) {
                    let arg2 = ctrl.resolve_arg(1);
                    let is_command_user = arg2.unwrap_and_mask().if_memory()
                        .zip(self.command_user.if_memory())
                        .filter(|(a, b)| a.address() == b.address())
                        .is_some();
                    if is_command_user {
                        let unit_source = ctrl.resolve_arg(2).unwrap_and_mask().if_custom()
                            .and_then(|x| self.call_tracker.custom_id_to_func(x));
                        self.candidate = Some((dest, unit_source));
                        ctrl.do_call_with_result(ctx.custom(0));
                        return;
                    }
                } else if self.inline_depth == 0 {
                    // The command may be handled in a separate function taking the
                    // command data.
                    if ctrl.resolve_arg(0) == self.arg_cache.on_entry(0) {
                        self.inline_depth = 1;
                        ctrl.analyze_with_current_state(self, dest);
                        self.inline_depth = 0;
                        ctrl.end_analysis();
                        return;
                    }
                }
                self.call_tracker.add_call_preserve_esp(ctrl, dest);
            }
            Operation::Jump { condition, to } => {
                if let Some((candidate, unit_source)) = self.candidate.take() {
                    let condition = ctrl.resolve(condition);
                    let ctx = ctrl.ctx();
                    let compares_result_to_1 = condition.if_arithmetic_eq_neq()
                        .filter(|&(l, r, _)| {
                            r == ctx.const_1() && l.unwrap_and_mask().if_custom() == Some(0)
                        })
                        .is_some();
                    let check_dat_requirements = self.check_dat_requirements;
                    if compares_result_to_1 &&
                        calls_function::<E>(ctrl.binary(), ctx, candidate, check_dat_requirements)
                    {
                        self.result = Some(candidate);
                        self.unit_source = unit_source;
                        ctrl.end_analysis();
                        return;
                    }
                }
                if to.if_constant().is_none() {
                    ctrl.end_branch();
                }
            }
            _ => (),
        }
    }
}

/// Returns true if `func` calls or tail calls `target`.
fn calls_function<'e, E: ExecutionState<'e>>(
    binary: &'e scarf::BinaryFile<E::VirtualAddress>,
    ctx: OperandCtx<'e>,
    func: E::VirtualAddress,
    target: E::VirtualAddress,
) -> bool {
    struct Analyzer<'e, E: ExecutionState<'e>> {
        target: E::VirtualAddress,
        found: bool,
    }

    impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for Analyzer<'e, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
            let dest = match *op {
                Operation::Call(dest) => dest,
                Operation::Jump { to, .. } => to,
                _ => return,
            };
            if ctrl.resolve_va(dest) == Some(self.target) {
                self.found = true;
                ctrl.end_analysis();
            }
        }
    }

    let mut analyzer = Analyzer::<E> {
        target,
        found: false,
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, func);
    analysis.analyze(&mut analyzer);
    analyzer.found
}

/// `func` is either `next_command_selected_unit`, or a function that sets its selection
/// position to 0 and tail calls it. Returns `next_command_selected_unit` if `func` is
/// one of those.
fn next_command_selected_unit<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    func: E::VirtualAddress,
    selections: Operand<'e>,
    unique_command_user: Operand<'e>,
) -> Option<E::VirtualAddress> {
    let (entry, reset_position) = match position_reset_tail_call::<E>(actx, func) {
        Some((entry, position)) => (entry, Some(position)),
        None => (func, None),
    };
    let position =
        next_command_selected_unit_position::<E>(actx, entry, selections, unique_command_user)?;
    if reset_position.is_some_and(|x| x != position) {
        return None;
    }
    Some(entry)
}

/// If `func` only writes 0 to a global u8 and jumps to another function,
/// returns (jump destination, the u8).
fn position_reset_tail_call<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    func: E::VirtualAddress,
) -> Option<(E::VirtualAddress, Operand<'e>)> {
    struct Analyzer<'e, E: ExecutionState<'e>> {
        position: Option<Operand<'e>>,
        result: Option<(E::VirtualAddress, Operand<'e>)>,
    }

    impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for Analyzer<'e, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
            let ctx = ctrl.ctx();
            match *op {
                Operation::Move(DestOperand::Memory(ref mem), value)
                    if self.position.is_none() =>
                {
                    let mem = ctrl.resolve_mem(mem);
                    if mem.size == MemAccessSize::Mem8 && mem.is_global() &&
                        ctrl.resolve(value) == ctx.const_0()
                    {
                        self.position = Some(ctx.memory(&mem));
                    } else {
                        ctrl.end_analysis();
                    }
                }
                Operation::Jump { condition, to } => {
                    if let Some(position) = self.position {
                        if condition == ctx.const_1() {
                            if let Some(to) = ctrl.resolve_va(to) {
                                self.result = Some((to, position));
                            }
                        }
                    }
                    ctrl.end_analysis();
                }
                _ => ctrl.end_analysis(),
            }
        }
    }

    let mut analyzer = Analyzer::<E> {
        position: None,
        result: None,
    };
    let mut analysis = FuncAnalysis::new(actx.binary, actx.ctx, func);
    analysis.analyze(&mut analyzer);
    analyzer.result
}

/// Returns the global u8 selection position of `next_command_selected_unit`, if `func`
/// is it.
///
/// It checks `position < 0xc`, then checks
/// `selections[unique_command_user * 0xc + position]` against null, and stores
/// `position + 1` back once it returns a unit or a null slot. Starting with a symbolic
/// position also rejects functions that set the position before reading it.
fn next_command_selected_unit_position<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    func: E::VirtualAddress,
    selections: Operand<'e>,
    unique_command_user: Operand<'e>,
) -> Option<Operand<'e>> {
    struct Analyzer<'e, E: ExecutionState<'e>> {
        selections: Operand<'e>,
        unique_command_user: Operand<'e>,
        position: Option<Operand<'e>>,
        reads_selection: bool,
        result: Option<Operand<'e>>,
        phantom: std::marker::PhantomData<(*const E, &'e ())>,
    }

    impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for Analyzer<'e, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
            let ctx = ctrl.ctx();
            match *op {
                Operation::Jump { condition, .. } => {
                    let condition = ctrl.resolve(condition);
                    let Some(position) = self.position else {
                        // `0xc > position`. Some versions have an unrelated one-time
                        // check before it.
                        self.position = condition.if_arithmetic(ArithOpType::GreaterThan)
                            .filter(|&(l, _)| l.if_constant() == Some(0xc))
                            .map(|(_, r)| r)
                            .filter(|r| r.if_mem8().filter(|mem| mem.is_global()).is_some());
                        return;
                    };
                    if self.reads_selection {
                        return;
                    }
                    // Mem[selections + (unique_command_user * 0xc + position) * ptr_size] == 0
                    let index = condition.if_arithmetic_eq_neq_zero(ctx)
                        .and_then(|(x, _)| x.if_memory())
                        .filter(|mem| mem.size == E::WORD_SIZE)
                        .and_then(|mem| {
                            mem.if_add_either(ctx, |x| {
                                x.if_arithmetic_mul_const(E::VirtualAddress::SIZE.into())
                            })
                        })
                        .filter(|&(_, base)| base == self.selections)
                        .map(|(index, _)| index);
                    self.reads_selection = index.and_then(|x| x.if_arithmetic_add())
                        .and_if_either_other(|x| x == position)
                        .and_then(|x| x.if_arithmetic_mul_const(0xc))
                        .filter(|&x| x == self.unique_command_user)
                        .is_some();
                }
                Operation::Move(DestOperand::Memory(ref mem), value) => {
                    let Some(position) = self.position else { return };
                    if !self.reads_selection || mem.size != MemAccessSize::Mem8 {
                        return;
                    }
                    let mem = ctrl.resolve_mem(mem);
                    if ctx.memory(&mem) == position {
                        let value = ctrl.resolve(value).unwrap_and_mask();
                        if value.if_arithmetic_add_const(1) == Some(position) {
                            self.result = Some(position);
                        }
                        ctrl.end_analysis();
                    }
                }
                _ => (),
            }
        }
    }

    let mut analyzer = Analyzer::<E> {
        selections,
        unique_command_user,
        position: None,
        reads_selection: false,
        result: None,
        phantom: Default::default(),
    };
    let mut analysis = FuncAnalysis::new(actx.binary, actx.ctx, func);
    analysis.analyze(&mut analyzer);
    analyzer.result
}

pub(crate) struct SaveReplayFuncs<Va: VirtualAddressTrait> {
    pub save_replay: Option<Va>,
    pub save_replay_by_name: Option<Va>,
    pub build_replay_file_path: Option<Va>,
}

/// Finds `save_replay(path)` and the two functions the "save the replay of the game that just
/// ended" path is built from: `save_replay_by_name(name, replace_existing)` and
/// `build_replay_file_path(name, out, out_size)`.
///
/// `save_replay_by_name` is recognized by its shape: it turns its name argument into a path with
/// `build_replay_file_path(name, buffer, 0x104)` and then hands that buffer to `save_replay`.
/// It is reached either from the "strREPLACE_ERR_s" error string it uses when an existing replay
/// file cannot be replaced, or, on versions which build that string inline instead of referencing
/// it, from the `save_replay_by_name("LastReplay", 1)` call of the game teardown code.
pub(crate) fn save_replay<'e, E: ExecutionState<'e>>(
    analysis: &AnalysisCtx<'e, E>,
    functions: &FunctionFinder<'_, 'e, E>,
) -> SaveReplayFuncs<E::VirtualAddress> {
    let binary = analysis.binary;
    let ctx = analysis.ctx;
    let funcs = functions.functions();
    let mut result = SaveReplayFuncs {
        save_replay: None,
        save_replay_by_name: None,
        build_replay_file_path: None,
    };

    let do_analysis = |func: E::VirtualAddress| -> EntryOf<SaveReplayFuncs<E::VirtualAddress>> {
        let mut analyzer = SaveReplayFunctionAnalyzer::<E> {
            result: SaveReplayFuncs {
                save_replay: None,
                save_replay_by_name: None,
                build_replay_file_path: None,
            },
            arg_cache: &analysis.arg_cache,
            state: SaveReplayState::FindFilenameCall,
            filepath_operand: None,
        };
        // Assume the second parameter was 0 to get a simpler branch
        // structure
        let mut exec = E::initial_state(ctx, binary);
        exec.move_resolved(
            &DestOperand::from_oper(analysis.arg_cache.on_entry(1)),
            ctx.constant(0),
        );
        let mut func_analysis = FuncAnalysis::with_state(binary, ctx, func, exec);
        func_analysis.analyze(&mut analyzer);
        if analyzer.result.build_replay_file_path.is_none() {
            return EntryOf::Retry;
        }
        // The path building call is what makes this save_replay_by_name; the save_replay call
        // after it is inlined on some versions.
        analyzer.result.save_replay_by_name = Some(func);
        EntryOf::Ok(analyzer.result)
    };

    // Keep looking for as long as save_replay itself hasn't been found, but don't discard
    // save_replay_by_name from a version where save_replay is inlined.
    let mut add_result = |new: SaveReplayFuncs<E::VirtualAddress>| {
        if new.save_replay.is_some() {
            result = new;
            true
        } else {
            if result.save_replay_by_name.is_none() {
                result = new;
            }
            false
        }
    };

    let str_refs = functions.string_refs(analysis, b"strREPLACE_ERR_s");
    for str_ref in &str_refs {
        let entry_result = entry_of_until(binary, &funcs, str_ref.use_address, |entry| {
            do_analysis(entry)
        }).into_option();

        if let Some(new) = entry_result {
            if add_result(new) {
                return result;
            }
        }
    }

    // In older versions, the calling function has no strings, but *that* function can be found by a
    // call of fn("LastReplay", 1)
    let str_refs = functions.string_refs(analysis, b"LastReplay");

    for str_ref in &str_refs {
        let entry_result = entry_of_until(binary, &funcs, str_ref.use_address, |entry| {
            let mut analyzer = LastReplayCallAnalyzer::<E> {
                result: None,
                string_address: str_ref.string_address,
            };
            let mut func_analysis = FuncAnalysis::new(binary, ctx, entry);
            func_analysis.analyze(&mut analyzer);

            let Some(target_func) = analyzer.result else {
                return EntryOf::Retry;
            };

            // Now we can repeat the same analysis as newer versions
            do_analysis(target_func)
        }).into_option();

        if let Some(new) = entry_result {
            if add_result(new) {
                return result;
            }
        }
    }

    result
}

struct LastReplayCallAnalyzer<'e, E: ExecutionState<'e>> {
    result: Option<E::VirtualAddress>,
    string_address: E::VirtualAddress,
}

impl<'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for LastReplayCallAnalyzer<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        if let Operation::Call(dest) = *op {
            if let Some(dest_addr) = ctrl.resolve_va(dest) {
                let arg0 = ctrl.resolve_arg(0);

                if let Some(arg0_const) = arg0.if_constant() {
                    if arg0_const == self.string_address.as_u64() {
                        let arg1 = ctrl.resolve_arg(1);
                        if arg1.if_constant() == Some(1) {
                            self.result = Some(dest_addr);
                            ctrl.end_analysis();
                        }
                    }
                }
            }
        }
    }
}

struct SaveReplayFunctionAnalyzer<'a, 'e, E: ExecutionState<'e>> {
    result: SaveReplayFuncs<E::VirtualAddress>,
    arg_cache: &'a ArgCache<'e, E>,
    state: SaveReplayState,
    filepath_operand: Option<scarf::Operand<'e>>,
}

enum SaveReplayState {
    FindFilenameCall,
    FindSaveReplayCall,
}

impl<'a, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for SaveReplayFunctionAnalyzer<'a, 'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match self.state {
            SaveReplayState::FindFilenameCall => {
                match *op {
                    Operation::Call(dest) => {
                        if let Some(dest_addr) = ctrl.resolve_va(dest) {
                            let arg0 = ctrl.resolve_arg(0);
                            let arg2 = ctrl.resolve_arg(2);

                            // Look for a call to construct a full filepath:
                            //   func(filename, output, MAX_PATH)
                            if arg0 == self.arg_cache.on_entry(0) &&
                               arg2.if_constant() == Some(0x104) {
                                self.result.build_replay_file_path = Some(dest_addr);
                                self.filepath_operand = Some(ctrl.resolve_arg(1));
                                self.state = SaveReplayState::FindSaveReplayCall;
                                // Assume this call returns non-zero for later branches
                                let ctx = ctrl.ctx();
                                ctrl.do_call_with_result(ctx.const_1());
                            }
                        }
                    }
                    _ => (),
                }
            }
            SaveReplayState::FindSaveReplayCall => {
                if let Operation::Call(dest) = *op {
                    // Look for a call that passes just the full filepath
                    if let Some(dest_addr) = ctrl.resolve_va(dest) {
                        let arg0 = ctrl.resolve_arg(0);
                        // The expected function only has 1 argument, but there are some versions
                        // (namely <= 1.20.10) that have inlined the function and will instead have
                        // a create_file call
                        let arg1 = ctrl.resolve_arg(1);
                        if arg1.if_constant() == Some(0x40000000) {
                            ctrl.end_analysis();
                            return;
                        }

                        if let Some(expected) = self.filepath_operand {
                            if arg0 == expected {
                                self.result.save_replay = Some(dest_addr);
                                ctrl.end_analysis();
                            }
                        }
                    }
                }
            }
        }
    }
}

pub(crate) fn cancel_unit<'e, E: ExecutionState<'e>>(
    analysis: &AnalysisCtx<'e, E>,
    process_commands: E::VirtualAddress,
    process_commands_switch: &CompleteSwitch<'e>,
) -> CancelUnit<E::VirtualAddress> {
    struct Analyzer<'a, 'e, E: ExecutionState<'e>> {
        result: &'a mut CancelUnit<E::VirtualAddress>,
        branch: E::VirtualAddress,
        player_check_seen: bool,
        before_switch: bool,
        inline_depth: u8,
    }

    impl<'a, 'e, E: ExecutionState<'e>> scarf::Analyzer<'e> for Analyzer<'a, 'e, E> {
        type State = analysis::DefaultState;
        type Exec = E;
        fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
            match *op {
                Operation::Call(dest) => {
                    if self.before_switch {
                        return;
                    }
                    if self.player_check_seen {
                        self.result.cancel_unit = ctrl.resolve_va(dest);
                        ctrl.end_analysis();
                        return;
                    } else {
                        if self.inline_depth == 0 && let Some(dest) = ctrl.resolve_va(dest) {
                            self.inline_depth = 1;
                            ctrl.analyze_with_current_state(self, dest);
                            self.inline_depth = 0;
                            ctrl.end_analysis();
                        }
                    }
                }
                Operation::Jump { to, condition } => {
                    if self.player_check_seen {
                        ctrl.end_analysis();
                        return;
                    }
                    if to.if_constant().is_none() {
                        if self.before_switch {
                            self.before_switch = false;
                            ctrl.clear_all_branches();
                            ctrl.end_branch();
                            ctrl.add_branch_with_current_state(self.branch);
                        } else {
                            ctrl.end_branch();
                        }
                    } else {
                        let condition = ctrl.resolve(condition);
                        let player_offset = E::struct_layouts().unit_player();
                        if let Some((l, r, eq)) = condition.if_arithmetic_eq_neq() &&
                            Operand::either(l, r, |x| x.if_mem8_offset(player_offset)).is_some()
                        {
                            ctrl.continue_at_eq_address(eq, to);
                            self.player_check_seen = true;
                        }
                    }
                }
                _ => (),
            }
        }
    }

    let binary = analysis.binary;
    let ctx = analysis.ctx;

    // cancel_unit is called for both command 0x18 (non-zerg cancel building),
    // 0x19 (zerg cancel building), both check unit.player == command_user before
    // calling cancel.
    let mut result = CancelUnit {
        cancel_unit: None,
    };

    let mut prev_result = None;
    for command_id in [0x18, 0x19] {
        let branch = match process_commands_switch.branch(binary, ctx, command_id) {
            Some(s) => s,
            None => return result,
        };

        let mut analyzer = Analyzer::<E> {
            player_check_seen: false,
            before_switch: true,
            branch,
            result: &mut result,
            inline_depth: 0,
        };

        let mut exec_state = E::initial_state(ctx, binary);
        // Set arg3 to 1 so the replay-specific switch will be skipped
        exec_state.move_resolved(
            &DestOperand::from_oper(analysis.arg_cache.on_entry(2)),
            ctx.const_1(),
        );
        let mut analysis =
            FuncAnalysis::custom_state(binary, ctx, process_commands, exec_state, Default::default());
        analysis.analyze(&mut analyzer);
        // Check both command ids in tests
        if crate::test_assertions() {
            let cancel = result.cancel_unit.expect("Failed");
            if let Some(prev) = prev_result {
                assert_eq!(prev, cancel);
            } else {
                prev_result = Some(cancel);
            }
        } else {
            if result.cancel_unit.is_some() {
                break;
            }
        }
    }
    result
}

/// Finds `local_selection` from the function that clears both selection arrays: it zeroes
/// `selections` and one array that is an exact fraction of its size, which is the single
/// player row that the local selection is.
pub(crate) fn local_selection<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    selections: Operand<'e>,
    functions: &FunctionFinder<'_, 'e, E>,
) -> Option<Operand<'e>> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let selections_address = selections.if_constant()?;
    let funcs = functions.functions();
    let global_refs = functions.find_functions_using_global(
        actx,
        E::VirtualAddress::from_u64(selections_address),
    );
    let mut result = None;
    for global_ref in &global_refs {
        let new = entry_of_until(binary, &funcs, global_ref.use_address, |entry| {
            let mut analyzer = ClearSelectionsAnalyzer::<E> {
                selections_address,
                result: None,
                clears: [(0, 0, 0); 4],
                clear_count: 0,
                phantom: Default::default(),
            };
            let mut analysis = FuncAnalysis::new(binary, ctx, entry);
            analysis.analyze(&mut analyzer);
            match analyzer.result {
                Some(s) => EntryOf::Ok(ctx.constant(s)),
                None => EntryOf::Retry,
            }
        }).into_option();
        if single_result_assign(new, &mut result) {
            break;
        }
    }
    result
}

struct ClearSelectionsAnalyzer<'e, E: ExecutionState<'e>> {
    selections_address: u64,
    result: Option<u64>,
    /// (callee, address, byte size) of the zeroing calls seen so far.
    clears: [(u64, u64, u64); 4],
    clear_count: u8,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for ClearSelectionsAnalyzer<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        let Operation::Call(dest) = *op else {
            return;
        };
        let ctx = ctrl.ctx();
        // Both arrays are zeroed by the same memset; requiring that keeps unrelated calls
        // whose first argument happens to resolve to a constant out of the pairing.
        let callee = match ctrl.resolve_va(dest) {
            Some(s) => s.as_u64(),
            None => return,
        };
        if ctrl.resolve_arg(1) != ctx.const_0() {
            return;
        }
        let address = match ctrl.resolve_arg(0).if_constant() {
            Some(s) if s > 0x1000 => s,
            _ => return,
        };
        let size = match ctrl.resolve_arg(2).if_constant() {
            Some(s) if s != 0 => s,
            _ => return,
        };
        let index = self.clear_count as usize;
        if index < self.clears.len() {
            self.clears[index] = (callee, address, size);
            self.clear_count += 1;
        }
        for &(other_callee, other_address, other_size) in self.clears.iter().take(index) {
            if other_callee != callee {
                continue;
            }
            let pair = [(address, size, other_address, other_size),
                (other_address, other_size, address, size)];
            for &(row, row_size, all, all_size) in &pair {
                let players = all_size.checked_div(row_size).unwrap_or(0);
                // Both arrays are part of the same statically allocated selection storage,
                // so they cannot be far apart; without that an argument that only happens to
                // resolve to a constant can pair up with the real clear.
                let near = row >= all.saturating_sub(all_size.saturating_mul(2)) &&
                    row <= all.saturating_add(all_size.saturating_mul(2));
                if all == self.selections_address && row != all && near &&
                    players >= 2 && players <= 0x10 && all_size % row_size == 0
                {
                    self.result = Some(row);
                    ctrl.end_analysis();
                    return;
                }
            }
        }
    }
}

/// Finds `selection_hotkey_last_used_frames` from the select command handler: after applying
/// a selection it stamps the current frame into the history group it just overwrote, which is
/// the only place a global u16 array is written with the frame counter.
pub(crate) fn selection_hotkey_last_used_frames<'e, E: ExecutionState<'e>>(
    actx: &AnalysisCtx<'e, E>,
    process_commands_switch: &CompleteSwitch<'e>,
    game_frame_count: Operand<'e>,
) -> Option<Operand<'e>> {
    let binary = actx.binary;
    let ctx = actx.ctx;
    let frame_count_address = game_frame_count.if_memory()?.if_constant_address()?;
    let select = process_commands_switch.branch(binary, ctx, 0x9)?;
    let mut analyzer = SelectionHistoryAnalyzer::<E> {
        result: None,
        frame_count_address,
        inline_depth: 0,
        phantom: Default::default(),
    };
    let mut analysis = FuncAnalysis::new(binary, ctx, select);
    analysis.analyze(&mut analyzer);
    analyzer.result
}

struct SelectionHistoryAnalyzer<'e, E: ExecutionState<'e>> {
    result: Option<Operand<'e>>,
    frame_count_address: u64,
    inline_depth: u8,
    phantom: std::marker::PhantomData<(*const E, &'e ())>,
}

impl<'e, E: ExecutionState<'e>> analysis::Analyzer<'e> for SelectionHistoryAnalyzer<'e, E> {
    type State = analysis::DefaultState;
    type Exec = E;
    fn operation(&mut self, ctrl: &mut Control<'e, '_, '_, Self>, op: &Operation<'e>) {
        match *op {
            Operation::Call(dest) => {
                if self.inline_depth < 2 {
                    if let Some(dest) = ctrl.resolve_va(dest) {
                        self.inline_depth += 1;
                        ctrl.analyze_with_current_state(self, dest);
                        self.inline_depth -= 1;
                        if self.result.is_some() {
                            ctrl.end_analysis();
                        }
                    }
                }
            }
            Operation::Move(DestOperand::Memory(ref mem), value) => {
                if mem.size != MemAccessSize::Mem16 {
                    return;
                }
                let value = ctrl.resolve(value);
                let is_frame_count = value.unwrap_and_mask().if_memory()
                    .and_then(|x| x.if_constant_address()) == Some(self.frame_count_address);
                if !is_frame_count {
                    return;
                }
                let mem = ctrl.resolve_mem(mem);
                let (base, offset) = mem.address();
                if offset > 0x1000 && base.if_constant().is_none() {
                    let ctx = ctrl.ctx();
                    self.result = Some(ctx.constant(offset));
                    ctrl.end_analysis();
                }
            }
            _ => (),
        }
    }
}
