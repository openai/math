module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarWork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeTiming
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Computing the wire program; the workload for a write

Supplements `Timing` with feasibility. The decoder and final
wires can be set up given local calendar information for printing,
and we can also do computations particular to a fixed pen and bank
(`WriteHere`) and dispatch from `PrintHere`.

See Cp1, Cr.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.UPar

open Ultra Feas Param Code Cal

/-- Feasibility of the yearly wire programs. -/
class WireExec [Built] [Device] : Prop where
  shift [Session] {p} {W : Work} {y : Var ℕ} : YearHere W y → ∀ {w : Hy Wire}, Std YY w →
    Comp (plan p) W (shift y w)
  dil [Session] {p} {W : Work} {y : Var ℕ} : YearHere W y → ∀ {w : Hy Wire}, Std YY w →
    Comp (plan p) W (dil y w)
  coeff [Session] {p} {W : Work} {w : Hy Wire} : Std YY w → Comp (plan p) W (coeff w)

variable [Device]

/-- Workload on which we want to compute requests for writes.
The location in the macro and the bank are fixed. -/
structure WriteHere [Session] (W : Work) (k : Var ℤ) (b : Hy Bool)
    (s : Hy ℕ) : Prop extends PrintHere W k where
  bank : Here W (cal.stackBank k = b)
  slot : Here W ((k % cal.macroStacks).toNat = s)
  valid : Ev (s < groups*m)

/-- Feasibility of the payloads themselves. -/
class MailExec [Mailbox] : Prop where
  comp [Session] {W : Work} {k : Var ℤ} {b s} : WriteHere W k b s → ∀ {l : Hy Lane},
    Ev (l ∈ lanes laneN laneR) → ∀ (i j : Hy (Fin 4)) {q : Var ℝ},
    Comp (plan .low) W q → Comp (plan .low) W (payload k l i j q)

section Workload

variable [Session]
variable {W V : Work} {k : Var ℤ} {l : Hy Lane}

namespace WriteHere

variable {b : Hy Bool} {s : Hy ℕ} (h : WriteHere W k b s)
include h

lemma mono (e : V ⊒[model] W) : WriteHere V k b s :=
  ⟨h.toPrintHere.mono e, h.bank.mono e, h.slot.mono e, h.valid⟩

lemma job (hl : Ev (l ∈ lanes laneN laneR)) [Point] (a : Active W) :
    Job k l := ⟨h.alive a, hl⟩

lemma mem_pen (hl : Ev (l ∈ lanes laneN laneR)) : Ev ((s,l) ∈ pens) :=
  (ev_and.mpr ⟨h.valid, hl⟩).mono fun hs =>
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hs.1, hs.2⟩

lemma pen {l : Var Lane} : Here W (cal.pen k l = (s,l)) :=
  here_all Prod.ext ¿h.slot rfl

lemma gate [WriterMap] {l : Var Lane} :
    Here W (jobGate k l = writeGate b (s,l)) :=
  here_all congrArg₂ writeGate ¿h.bank ¿h.pen

lemma wire [WriterMap] {l : Var Lane} {i : Var (Fin 4)} :
    Here W (jobWire k l i = endingWire b ((s,l),i)) :=
  here_all congrArg₂ endingWire ¿h.bank (Prod.ext ¿h.pen rfl)

end WriteHere

lemma PrintHere.dispatch (h : PrintHere W k) {p : Precision}
    {E : Hy Type} [∀ [UIdx], Coords E] {x : Vars E}
    (cases : ∀ {V}, V ⊒[model] W → ∀ {b s}, WriteHere V k b s → Comp (plan p) V x) :
    Comp (plan p) W x := by
  have hm : Here W ((k % cal.macroStacks).toNat < groups*m) := by
    apply Here.of_all
    intro _ _
    change _ < cal.macroStacks
    have := Int.emod_lt_of_pos k (Int.natCast_pos.mpr cal.macroStacks_pos)
    have := cal.macroStacks_pos
    omega
  have hs : Std TicketLvl (groups*m) := by upar
  have f := (Few.of_finite h.year.bank).map₂ (h.pos.run.few hs hm) Prod.mk
  refine Comp.dispatch (plan p) f ?_
  intro j ac
  have e := here_cut (W := W) ((cal.stackBank k, (k % cal.macroStacks).toNat) = j)
  exact cases (.cut _) ⟨h.mono (.cut _), e.map (congrArg Prod.fst), e.map (congrArg Prod.snd),
    ac.ev (here_all lt_of_eq_of_lt (congrArg Prod.snd (Eq.symm ¿e))
      ¿(hm.mono (M := model) (.cut _)))⟩

variable [DeviceOK]

namespace PrintHere

variable (h : PrintHere W k) {p : Precision}
include h

lemma write :
    Comp (plan p) W (E := ℝ) ((cal.write k : ℝ) - cal.stackCycle k) := by
  have hs : Std TicketLvl (2 * r) := by upar
  refine ((Comp.nat_std hs).mul h.year.slip).congr (.of_all ?_)
  intro _ _
  rw [Calendar.write, Int.cast_add, add_sub_cancel_left]
  push_cast
  rfl

lemma sense (hl : Std YY l) :
    Comp (plan p) W (E := ℝ) ((cal.sense k l : ℝ) - cal.write k) := by
  have hs : Std YY (Lane.delay cal.r l) :=
    std_cal_r.map₂ hl Lane.delay
  refine ((Comp.nat_std (hs.mono YY_le_TicketLvl)).mul h.year.slip).neg.congr (.of_all ?_)
  intro _ _
  rw [Calendar.sense, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    sub_right_comm, sub_self, zero_sub]

lemma ending (hl : Std YY l) :
    Comp (plan p) W (E := ℝ) ((cal.ending k l : ℝ) - cal.write k) := by
  have hs : Std TicketLvl (5 * m) := by upar
  refine ((h.sense hl).sub ((Comp.nat_std hs).mul h.year.stackCycles)).congr (.of_all ?_)
  intro _ _
  rw [Calendar.ending, sub_right_comm]
  push_cast
  rfl

lemma readBeg (hl : Std YY l) :
    Comp (plan p) W (E := ℝ) ((readBeg k l : ℝ) - cal.write k) := by
  have hs : Std TicketLvl (D0 * m) := by upar
  refine ((h.sense hl).sub ((Comp.nat_std hs).mul h.year.stackCycles)).congr (.of_all ?_)
  intro _ _
  rw [CPU.readBeg, sub_right_comm]
  push_cast
  rfl
end PrintHere
end Workload

/-! ## Locating cycles in the decoding and write window

Even crossing a year boundary, at most the preceding macro is needed.
Thus `PrintHere` can look up plate labels given small computable offsets.
-/

lemma slip_le_two [UIdx] {y z : ℕ} (h : y ≤ 2*z) :
    cal.slip y ≤ 2 * cal.slip z := by
  change Calendar.slipRound _ _ ≤ _
  rw [Calendar.slipRound_eq]
  refine (Nat.floor_lt (mul_nonneg slipSlope_pos.le (Nat.cast_nonneg _))).mpr ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  have hz : slipSlope * z < cal.slip z := by
    change _ < (Calendar.slipRound slipSlope z : ℝ)
    simpa only [mul_one] using
      (Calendar.slipRound_mem slipSlope_pos.le (show (0:ℝ) < 1 from zero_lt_one) z).1
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hz zero_lt_two)
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) slipSlope_pos.le

private lemma prev_length [UIdx] (a : ℤ) (ha : 2 ≤ cal.yearOfMacro a) :
    cal.macroCycles (cal.yearOfMacro a) ≤ 2 * cal.macroCycles (cal.yearOfMacro (a-1)) := by
  rcases cal.mode with ⟨_, e⟩ | _run
  · rw [cal.yearOfMacro_stop e, cal.yearOfMacro_stop e]; omega
  have h := cal.startMacro_le (a := a) (by omega)
  have p := cal.startMacro_strictMono
    (show cal.yearOfMacro a - 1 < cal.yearOfMacro a by omega)
  have q : cal.yearOfMacro a - 1 ≤ cal.yearOfMacro (a-1) :=
    (cal.le_yearOfMacro_iff (by omega)).mpr (by omega)
  unfold Calendar.macroCycles
  rw [mul_left_comm 2]
  apply Nat.mul_le_mul_left
  unfold Calendar.stackCycles
  rw [mul_left_comm 2]
  exact Nat.mul_le_mul_left _ (slip_le_two (by omega))

lemma readBeg_eq [UIdx] (k l) : readBeg k l = cal.stackCycle k -
    ((Lane.offset l : ℤ) + D0 * (m : ℤ)) * cal.stackCycles (cal.yearOfStack k) := by
  rw [readBeg, Calendar.sense, Calendar.write, Lane.delay, add_mul,
    ← sub_sub]
  congr 1
  rw [Nat.cast_add, add_mul, ← sub_sub, sub_right_comm, Nat.cast_mul 2, Nat.cast_ofNat,
    add_sub_cancel_right, Nat.cast_mul, Calendar.stackCycles, Nat.cast_mul, mul_assoc]
  rfl

omit [Device] in
lemma offset_lane {N R} {l} (h : l ∈ lanes N R) : l.offset ≤ N := by
  rcases l with ⟨_, _|_⟩
  · exact Nat.zero_le _
  exact (mem_lanes_dark.mp h).1

lemma Job.macro_window [Scale] {k : Hy ℤ} {l : Hy Lane} (h : Job k l) :
    Ev (∀ i, readBeg k l ≤ i → i ≤ cal.write k →
      cal.macroOfStack k - 1 ≤ cal.macroOfCycle i ∧
      cal.macroOfCycle i ≤ cal.macroOfStack k) := by
  have hy : Ev (1 < cal.yearOfMacro (cal.macroOfStack k)) := h.1.late.gt (.const _)
  have hm : Ev (2 * (laneN + D0*m) ≤ groups*m) := by upar
  filter_upwards [hy, h.lane, hm] with _ hy hl hm i hi hi'
  constructor
  · apply cal.le_macroOfCycle_iff.mpr
    apply le_trans _ hi
    rw [readBeg_eq]
    let a := cal.macroOfStack k
    have hu : cal.macroCycle a ≤ cal.stackCycle k := by
      rw [← Calendar.stackCycle_macroStack]
      exact cal.stackCycle_strictMono.monotone (cal.macroStack_le k)
    have hlen := cal.macroCycle_add_one (a-1)
    rw [sub_add_cancel] at hlen
    apply le_sub_iff_add_le.mpr
    apply le_trans _ hu
    rw [hlen]
    apply add_le_add le_rfl
    have hl' : 2 * (l.offset + D0*m) ≤ cal.macroStacks :=
      le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (offset_lane hl) _)) hm
    have hwin := le_trans (Nat.mul_le_mul_right _ hl') (prev_length a hy)
    rw [mul_assoc] at hwin
    exact_mod_cast Nat.le_of_mul_le_mul_left hwin (by decide)
  · simpa only [Calendar.macroOfCycle, Calendar.stackOfCycle_write] using
      cal.macroOfCycle_monotone hi'

lemma PrintHere.plate_decoder [DeviceOK] [Session] {W : Work} {k : Var ℤ} (h : PrintHere W k)
    {l : Hy Lane} (hl : Ev (l ∈ lanes laneN laneR)) {i : Var ℤ}
    (hi : Here W (CPU.readBeg k l ≤ i ∧ i ≤ cal.write k))
    {p} (d : Comp (plan p) W (E := ℝ) ((i : ℝ) - cal.write k)) :
    PlateHere W (cal.label i) := by
  refine h.plate_cycle ?_ ((d.add h.write).congr (.of_all (sub_add_sub_cancel ..)))
  refine Here.of fun a => ?_
  have job : Job k l := ⟨h.alive a, hl⟩
  filter_upwards [job.macro_window, hi.ev a] with _ e hi
  have := e i hi.1 hi.2
  rw [abs_le]
  omega

lemma PrintHere.plate_ending [DeviceOK] [Session] {W : Work} {k : Var ℤ}
    (h : PrintHere W k) {l : Hy Lane} (hl : Ev (l ∈ lanes laneN laneR)) :
    PlateHere W (cal.label (cal.ending k l)) := by
  refine h.plate_decoder hl ?_ (h.ending (p := .low) (std_lane hl))
  filter_upwards [readBeg_lt] with _ e _ _
  exact ⟨(e k l).le, ((cal.ending_lt_sense k l).trans (cal.sense_lt_write k l)).le⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
