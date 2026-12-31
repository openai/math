module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeSchedule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarScale

/-!
# Timing

Emission/reception rules and calendar slots. See Ve (especially Ve1),
Vg, Vj. `Emit g i y` means: enabled in cycle `i` (within the current
`Scale`), sender year `y`. `Send w i y` is for a specific wire;
`Recv w j i y` adds the receiving cycle, equivalently `j = arrive w i y`.

`Job k l` is a write (stack `k`, lane `l`). Write gates receive exactly
for these jobs. Their unique ending wires have emission time
`cal.ending k l`; even their upstream decoding only needs to read
from cycle `readBeg k l` onwards.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace CPU
open scoped FilterAll

open Ultra Param Code Cal

/-- Yearly bounds on wire programs. -/
class WireOK [Built] [Device] : Prop where
  shift_le {y : Hy ℕ} : LateYear y →
    Ev (∀ w ∈ layout.wires, |shift y w| ≤ cal.h y ^ σR)
  dil_le {y : Hy ℕ} : LateYear y →
    Ev (∀ w ∈ layout.wires, |dil y w| ≤ cal.h y ^ (0.8 : ℝ))

section
variable [Device]

def arrive [Built] : Hy (Wire → ℤ → ℕ → ℤ) :=
  fun w i y => i + layout.len w * (cal.slip (w.src.nextY y) : ℤ)

def jobGate [WriterMap] : Hy (ℤ → Lane → Gate) :=
  fun k l => writeGate (cal.stackBank k) (cal.pen k l)

def jobWire [WriterMap] : Hy (ℤ → Lane → Fin 4 → Wire) :=
  fun k l s => endingWire (cal.stackBank k) (cal.pen k l, s)

def readBeg : Hy (ℤ → Lane → ℤ) :=
  fun k l => cal.sense k l - D0 * m * (cal.stackCycles (cal.yearOfStack k) : ℤ)

section
variable [Scale]

def Emit [Schedule] (g : Hy Gate) (i : Hy ℤ) (y : Hy ℕ) : Prop :=
  AliveYear (cal.yearOfCycle i) ∧ Ev (emit g i = some y)

def Send [Schedule] [Built] (w : Hy Wire) (i : Hy ℤ) (y : Hy ℕ) : Prop :=
  Ev (w ∈ layout.wires) ∧ Emit w.src i y

def Recv [Schedule] [Built] (w : Hy Wire) (j i : Hy ℤ) (y : Hy ℕ) : Prop :=
  Ev (w ∈ layout.wires) ∧ AliveYear (cal.yearOfCycle j) ∧ Ev (recv w j = some (i, y))

def Job (k : Hy ℤ) (l : Hy Lane) : Prop :=
  AliveYear (cal.yearOfStack k) ∧ Ev (l ∈ lanes laneN laneR)
end

/-! ## Timing contract of the circuit -/

class ScheduleOK [Built] [WriterMap] [Schedule] : Prop where
  mem : Ev (∀ g i y, emit g i = some y →
    g ∈ layout.emitters ∧ g.bank = Calendar.bank y ∧ cal.active y i)
  recv_iff : Ev (∀ w ∈ layout.wires, ∀ j i y,
    recv w j = some (i, y) ↔ emit w.src i = some y ∧ j = arrive w i y)
  active_recv : Ev (∀ w ∈ layout.wires, ∀ j i y, recv w j = some (i, y) →
    cal.active (w.src.nextY y) j)
  powered [Scale] {g : Hy Gate} {i : Hy ℤ} {y : Hy ℕ} : Emit g i y →
    ∀ {j : Hy ℤ}, (j : ℝ) - i ≲[powb] 1 →
      Ev (cal.active y j ∧ cal.active (g.nextY y) j)
  recv_job [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    ∀ s : Hy (Fin 4),
    Ev (recv (jobWire k l s) (cal.write k) = some (cal.ending k l, cal.yearOfStack k))
  job [Scale] {w : Hy Wire} {j i : Hy ℤ} {y : Hy ℕ} : Recv w j i y →
    Ev (w.dst.gate.kind = .write) →
    ∃ (k : Hy ℤ) (l : Hy Lane), Job k l ∧ Ev (w.dst.gate = jobGate k l ∧ j = cal.write k)

end

/-! ## Standard indices -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Std.of_mem_fs {α : Type} {n : ℕ}
    {s : Hy (Finset α)} {x : Hy α}
    (hs : Std n s) (hx : Ev (x ∈ s)) : Std n x :=
  (hs.map (fun t => (t : Set α))).of_mem_finite (.of_forall s.finite_toSet) hx

section

variable [Built] [BuiltOK]

lemma std_gate {g : Hy Gate} (hg : Ev (g ∈ layout.gates)) : Std YY g :=
  (BuiltOK.std_layout.map (·.gates)).of_mem_fs hg

lemma std_wire {w : Hy Wire} (hw : Ev (w ∈ layout.wires)) : Std YY w :=
  (BuiltOK.std_layout.map (·.wires)).of_mem_fs hw

lemma std_terminal {t : Hy Terminal} (ht : Ev (t ∈ layout.terms)) : Std YY t :=
  (BuiltOK.std_layout.map (·.terms)).of_mem_fs ht

lemma std_node {n : Hy Node} (hn : Ev (n ∈ layout.nodes)) : Std YY n :=
  (BuiltOK.std_layout.map (·.nodes)).of_mem_fs hn

lemma std_link {l : Hy Link} (hl : Ev (l ∈ layout.links)) : Std YY l :=
  (BuiltOK.std_layout.map (·.links)).of_mem_fs hl

lemma std_route {p : Hy Route} (hp : Ev (p ∈ layout.paths)) : Std YY p :=
  (BuiltOK.std_layout.map (·.paths)).of_mem_fs hp

end

lemma std_lane {l : Hy Lane} (hl : Ev (l ∈ lanes laneN laneR)) : Std YY l := by
  have hs : Std YY (lanes laneN laneR) :=
    ((std_giant (k := 1330) (by decide)).mono (by decide)).map₂
      ((std_giant (k := 1270) (by decide)).mono (by decide)) lanes
  exact hs.of_mem_fs hl

/-! ## Emission and reception -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Gate.bank_next {g : Gate} {y : ℕ} (e : g.bank = Calendar.bank y) :
    g.outBank = Calendar.bank (g.nextY y) := by
  unfold Gate.outBank Gate.nextY
  split
  · rw [Calendar.bank_succ, e]
  exact e

private lemma factor {x y z u : Hy ℝ}
    (e : Ev (x = y*z)) (s : Std YY y) (p : Ev (0 < y)) (h : z ≐[Budget.level YY] u) :
    x ≐[Budget.level YY] u := by
  have e' : Ev (z = y⁻¹ * x) :=
    filter_all _ => (inv_mul_cancel_left₀ (¡p).ne' z).symm.trans (congrArg _ (¡e).symm)
  exact ⟨(Budget.Bound.of_ev_eq e).trans (s.level_bound.mul_left h.1),
    h.2.trans ((Budget.Bound.of_ev_eq e').trans
      ((s.map Inv.inv).level_bound.mul_left .rfl))⟩

variable [Device]

lemma alive_of_active [DeviceOK] [Scale] {y : Hy ℕ} {i : Hy ℤ}
    (h : Ev (cal.active y i)) : AliveYear y ↔ AliveYear (cal.yearOfCycle i) := by
  have h' : Ev (y ≤ cal.yearOfCycle i + 1 ∧ cal.yearOfCycle i ≤ y + 1) := by
    filter_upwards [h] with _ h
    unfold Calendar.active Calendar.Span at h
    omega
  exact ⟨(·.year_adj h'), (·.year_adj (h'.mono And.symm))⟩

lemma alive_nextY [DeviceOK] [Scale] {g : Hy Gate} {y : Hy ℕ} :
    AliveYear y ↔ AliveYear (g.nextY y) := by
  have h : Ev (y ≤ g.nextY y + 1 ∧ g.nextY y ≤ y + 1) :=
    .of_forall (by intro; unfold Gate.nextY; split <;> omega)
  exact ⟨(·.year_adj h), (·.year_adj (h.mono And.symm))⟩

section

variable [Schedule] [Scale]
variable {w : Hy Wire} {j i : Hy ℤ} {y : Hy ℕ}

namespace Emit

variable {g : Hy Gate} (h : Emit g i y)
include h

lemma alive : AliveYear (cal.yearOfCycle i) := h.1

lemma eq : Ev (emit g i = some y) := h.2

variable [Built] [WriterMap] [ScheduleOK]

lemma mem : Ev (g ∈ layout.emitters) :=
  filter_all _ => ((¡ScheduleOK.mem) _ _ _ ¡h.eq).1

lemma bank : Ev (g.bank = Calendar.bank y) :=
  filter_all _ => ((¡ScheduleOK.mem) _ _ _ ¡h.eq).2.1

lemma outBank : Ev (g.outBank = Calendar.bank (g.nextY y)) :=
  h.bank.mono Gate.bank_next

lemma active : Ev (cal.active y i) :=
  filter_all _ => ((¡ScheduleOK.mem) _ _ _ ¡h.eq).2.2

lemma powered (e : (j : ℝ) - i ≲[powb] 1) :
    Ev (cal.active y j ∧ cal.active (g.nextY y) j) :=
  ScheduleOK.powered h e

lemma year [DeviceOK] : AliveYear y :=
  (alive_of_active h.active).mpr h.alive

lemma nextY [DeviceOK] : AliveYear (g.nextY y) :=
  alive_nextY.mp h.year

end Emit

variable [Built]

namespace Send

variable (h : Send w i y)
include h

lemma mem : Ev (w ∈ layout.wires) := h.1

lemma emits : Emit w.src i y := h.2

variable [WriterMap] [ScheduleOK]

lemma receives [DeviceOK] : Recv w (arrive w i y) i y := by
  have hr : Ev (recv w (arrive w i y) = some (i, y)) :=
    filter_all _ => ((¡ScheduleOK.recv_iff) _ ¡h.mem _ _ _).mpr ⟨¡h.emits.eq, rfl⟩
  have ha : Ev (cal.active (w.src.nextY y) (arrive w i y)) :=
    filter_all _ => (¡ScheduleOK.active_recv) _ ¡h.mem _ _ _ ¡hr
  exact ⟨h.mem, (alive_of_active ha).mp h.emits.nextY, hr⟩

lemma dst_bank [BuiltOK] : Ev (w.dst.gate.bank = Calendar.bank (w.src.nextY y)) :=
  filter_all _ => ((¡BuiltOK.valid).bank ¡h.mem).symm.trans ¡h.emits.outBank

end Send

namespace Recv

variable (h : Recv w j i y)
include h

lemma mem : Ev (w ∈ layout.wires) := h.1

lemma alive : AliveYear (cal.yearOfCycle j) := h.2.1

lemma eq : Ev (recv w j = some (i, y)) := h.2.2

variable [WriterMap] [ScheduleOK]

lemma active : Ev (cal.active (w.src.nextY y) j) :=
  filter_all _ => (¡ScheduleOK.active_recv) _ ¡h.mem _ _ _ ¡h.eq

lemma at_arrival : Ev (j = arrive w i y) :=
  filter_all _ => (((¡ScheduleOK.recv_iff) _ ¡h.mem _ _ _).mp ¡h.eq).2

lemma lt : Ev (i < j) := by
  filter_upwards [h.at_arrival] with _ e
  rw [e]
  exact lt_add_of_pos_right _ (mul_pos (Int.natCast_pos.mpr (layout.len_pos _))
    (Int.natCast_pos.mpr (cal.slip_pos _)))

variable [DeviceOK]

lemma sends : Send w i y := by
  have he : Ev (emit w.src i = some y) :=
    filter_all _ => (((¡ScheduleOK.recv_iff) _ ¡h.mem _ _ _).mp ¡h.eq).1
  have ha : Ev (cal.active y i) :=
    filter_all _ => ((¡ScheduleOK.mem) _ _ _ ¡he).2.2
  have hy : AliveYear y := alive_nextY.mpr ((alive_of_active h.active).mpr h.alive)
  exact ⟨h.mem, (alive_of_active ha).mp hy, he⟩

variable [BuiltOK]

lemma duration : (j : ℝ) - i ≐[Budget.level YY] L := by
  refine factor (y := ↑(layout.len w)) ?_ ?_ ?_ h.sends.emits.nextY.same_slip
  · filter_upwards [h.at_arrival] with _ e
    rw [e]
    unfold arrive
    push_cast
    exact add_sub_cancel_left ..
  · ustd [BuiltOK.std_layout, std_wire h.mem]
  · exact .of_forall (Nat.cast_pos.mpr (layout.len_pos _))

lemma duration_time : cal.time j - cal.time i ≐[Budget.level YY] L :=
  factor (.of_forall (by intro; rw [mul_comm, sub_mul]; rfl))
    std_cal_P (.of_forall cal.P_pos) h.duration

end Recv
end

/-! ## Print jobs -/

omit [Device] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Calendar.year_write (c : Calendar) (k) :
    c.yearOfCycle (c.write k) = c.yearOfStack k := by
  rw [Calendar.yearOfCycle, Calendar.macroOfCycle, Calendar.stackOfCycle_write]
  rfl

omit [Device] in
lemma Lane.delay_pos {r} (hr : 0 < r) (l : Lane) :
    0 < Lane.delay r l :=
  Nat.add_pos_right _ (Nat.mul_pos (by decide) hr)

omit [Device] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Calendar.sense_lt_write (c : Calendar) (k l) :
    c.sense k l < c.write k :=
  sub_lt_self _ (mul_pos (Int.natCast_pos.mpr (Lane.delay_pos c.r_pos l))
    (Int.natCast_pos.mpr (c.slip_pos _)))

omit [Device] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Calendar.ending_lt_sense (c : Calendar) (k l) :
    c.ending k l < c.sense k l :=
  sub_lt_self _ (mul_pos (mul_pos (by decide) (Int.natCast_pos.mpr c.m_pos))
    (Int.natCast_pos.mpr (c.stackCycles_pos _)))

lemma readBeg_lt : Ev (∀ k l, readBeg k l < cal.ending k l) := by
  filter_upwards [(Std.const 5).lt_giant (show 0 < 1235 by decide)] with _ h k l
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (show 5 < (D0 : ℤ) from Int.ofNat_lt.mpr h)
      (Int.natCast_pos.mpr cal.m_pos)) (Int.natCast_pos.mpr (cal.stackCycles_pos _))) _

/-- Total reading distance, in year atoms. -/
def readAtoms : Hy (Lane → ℕ) :=
  fun l => D0 * m * (6*r) + Lane.delay r l

lemma readAtoms_eq [UIdx] (k l) :
    cal.write k - readBeg k l = readAtoms l * (cal.slip (cal.yearOfStack k) : ℤ) := by
  rw [readBeg, Calendar.sense, sub_sub, sub_sub_cancel, Calendar.stackCycles, readAtoms]
  change _ = (↑(D0 * m * cal.stackAtoms + Lane.delay cal.r l) : ℤ) * _
  push_cast
  rw [add_mul, mul_assoc (_ * (m : ℤ)), add_comm]

namespace Job

variable [Scale]
variable {k : Hy ℤ} {l : Hy Lane} (h : Job k l)
include h

lemma lane : Ev (l ∈ lanes laneN laneR) := h.2

lemma year : AliveYear (cal.yearOfStack k) := h.1

lemma write : AliveYear (cal.yearOfCycle (cal.write k)) :=
  h.year.congr (.of_forall (cal.year_write k).symm)

lemma duration [DeviceOK] :
    (cal.write k : ℝ) - readBeg k l ≐[Budget.level YY] L := by
  refine factor (y := ↑(readAtoms l)) ?_ ?_ ?_ h.year.same_slip
  · exact .of_forall (by intro; exact_mod_cast readAtoms_eq k l)
  · have s : Std YY D0 := (std_giant (k := 1235) (by decide)).mono (by decide)
    have : Std YY (↑(D0 * cal.m * cal.stackAtoms + Lane.delay cal.r l) : Hy ℝ) := by
      ustd [std_lane h.lane,
        show Std YY cal.m from std_cal.map Calendar.m, std_cal_stackAtoms, std_cal_r, s]
    exact this
  · exact .of_forall (Nat.cast_pos.mpr (Nat.add_pos_right _
      (Lane.delay_pos cal.r_pos l)))

lemma pen_mem : Ev (cal.pen k l ∈ pens) := by
  filter_upwards [h.lane] with _ hl
  apply Finset.mem_product.mpr
  exact ⟨Finset.mem_range.mpr <|
    (Int.toNat_lt (Int.emod_nonneg _ (Int.natCast_pos.mpr cal.macroStacks_pos).ne')).mpr
    (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr cal.macroStacks_pos)), hl⟩

variable [WriterMap] [Built] [WriterOK]

lemma gate_mem : Ev (jobGate k l ∈ layout.gates) :=
  filter_all _ => (¡WriterOK.valid).mem _ ¡h.pen_mem

-- We want dot notation with the job as witness, even for properties
-- that only need the fact of having defined a gate/wire for the job.

set_option linter.unusedSectionVars false

lemma kind : Ev ((jobGate k l).kind = .write) :=
  filter_all _ => (¡WriterOK.valid).kind _ _

lemma bank : Ev ((jobGate k l).bank = cal.stackBank k) :=
  filter_all _ => (¡WriterOK.valid).bank _ _

lemma dark : Ev (layout.dark (jobGate k l) = l.2.isSome) :=
  filter_all _ => (¡WriterOK.valid).dark _ _

variable (s : Hy (Fin 4))

lemma wire_mem : Ev (jobWire k l s ∈ layout.wires) :=
  filter_all _ => (((¡WriterOK.valid).incoming _ ¡h.pen_mem s).mpr rfl).1

lemma src_ordinary : Ev ((jobWire k l s).src.kind = .ordinary) :=
  filter_all _ => (¡WriterOK.valid).src _ _

lemma dst : Ev ((jobWire k l s).dst = ⟨jobGate k l, s⟩) :=
  filter_all _ => (¡WriterOK.valid).dst _ _ _

lemma incoming {w : Hy Wire} (hw : Ev (w ∈ layout.wires))
    (hd : Ev (w.dst = ⟨jobGate k l, s⟩)) :
    Ev (w = jobWire k l s) :=
  filter_all _ => ((¡WriterOK.valid).incoming _ ¡h.pen_mem s).mp ⟨¡hw, ¡hd⟩

variable [Schedule] [ScheduleOK]

lemma receives : Recv (jobWire k l s) (cal.write k) (cal.ending k l) (cal.yearOfStack k) :=
  ⟨h.wire_mem s, h.write, ScheduleOK.recv_job h s⟩

end Job

/-! ## Payload requests

Each stack and lane needs 4×4 payloads, indexed by the terminal of the write
gate and that of its ending gate. The decoder will provide a specific
differential expression applied to each payload, to high precision.
See Cp and Cr.
-/

def Hg : Hy (ℕ → ℝ) :=
  fun y => cal.h y ^ (1 - 0.82 * δ)

/-- The differential expression on a payload with codec coefficients c.
`a` is power index at the payload width scale, `b` is derivative index
at scale Hg. -/
def diffRead : Hy (ℕ → (ℝ → ℂ) → (ℕ → ℕ → ℂ) → ℝ → ℂ) :=
  fun y g c q =>
    ∑ a ∈ Finset.range cpOrder, ∑ b ∈ Finset.range cpOrder,
      c a b * ((((q - 1)/cal.h y ^ β)^a * Hg y ^ b : ℝ) : ℂ) * iteratedDeriv b g q

/-- Payload requirements in year y. -/
def RequestOK [Scale] (y : Hy ℕ) (g : Hy (ℝ → ℂ)) : Prop :=
  Ev (ContDiff ℝ cpOrder g) ∧
  Ev (∀ q, ‖g q‖ ≤ 1 ∧ (cal.h y ^ β < |q-1| → g q = 0)) ∧
  ∀ j : Hy ℕ, Ev (j ≤ cpOrder) → ∀ q : Hy ℝ,
    (Hg y ^ j * ‖iteratedDeriv j g q‖) ≲[sub] 1

class Mailbox where
  payload : Hy (ℤ → Lane → Fin 4 → Fin 4 → ℝ → ℂ)

export Mailbox (payload)

class MailOK [Mailbox] : Prop where
  request [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    ∀ s t : Hy (Fin 4), RequestOK (cal.yearOfStack k) (payload k l s t)

end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
