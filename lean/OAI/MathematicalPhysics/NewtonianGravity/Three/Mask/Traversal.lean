module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Digital
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two-shift traversal (§CG.1)

One turn: execute the parent program consisting of four stages, moving
up then down. Advance the role by one. Doing this for all roles realizes
a single step of the child machine.

This file sets up the parent program, the bridge (see `Digital`), and
two pins at the first and last nominal crossings; and proves the bridge contract,
including path correctness, locality, and privacy of corrected
Hamiltonian sums. See `Emulation.Sound.bridge_ok` and
`Emulation.Sound.expand_ok` (for expanding the hatch journal).

## Plan

In turn `a` we call each stage with its own stage-entry role. We enter each
stage at one of two child states: `x` or `M.step x`, according to the flag
`src`. This is also the nominal side on entry; i.e., has the nominal
command been applied? Leave on side `dst`.

* On up-crossing turns, stage 1 (the plus phase) actually crosses, and
  stage 2 plus the start of stage 3 are therefore on the far side (`true`).
* After an up-crossing, except in the very last turn, stage 3 (the minus
  phase) takes us back; in that last turn there is no down-crossing.
* Other turns stay near. Only the last turn ends on the far side.

Generic rule: mark `across` every stage that starts AND ends on the
far side; these alone are to be charged to the next child state
(tracking sides even if that child state equals `x`).
For *charged* terms of the given state, such a stage therefore acts on
the near side instead. This exactly corrects the nominal flag so that,
at a given point of a given stage, it depends only on whether the stage
itself crosses. That population is all we need for the local counts.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask

variable {d K : ℕ} {A : Type}

/-! ## Rotor itinerary -/

namespace Rotor

variable (R : Rotor)

/-- Doing both shifts. -/
def both (a : ℕ) : ℕ := R.down (R.up a)

/-- Final turn. -/
def finalTurn (a : ℕ) := decide (a + 1 = R.q)

/-- Stage-entry role in turn a. -/
def role (a : ℕ) : Leg → ℕ
  | .plus => a
  | .toMinus | .minus => R.up a
  | .toPlus => R.both a

/-- Entry side. -/
def src (a : ℕ) : Leg → Bool
  | .plus => false
  | .toMinus | .minus => R.crossesUp a
  | .toPlus => R.finalTurn a

/-- Exit side. -/
def dst (a : ℕ) : Leg → Bool
  | .plus | .toMinus => R.crossesUp a
  | .minus | .toPlus => R.finalTurn a

namespace OK
variable {R} (h : R.OK)
include h

theorem q_pos : 0 < R.q := (Nat.zero_le _).trans_lt h.lt

theorem up_lt (a : ℕ) : R.up a < R.q := Nat.mod_lt _ h.q_pos

theorem both_lt (a : ℕ) : R.both a < R.q := Nat.mod_lt _ h.q_pos

theorem role_lt {a : ℕ} (ha : a < R.q) : ∀ k, R.role a k < R.q
  | .plus => ha
  | .toMinus | .minus => h.up_lt _
  | .toPlus => h.both_lt _

theorem both_eq (a : ℕ) : R.both a = (a + 1) % R.q := by
  unfold both down up
  rw [Nat.mod_add_mod]
  rw [show a + R.jump + (R.q - R.hop) = a + 1 + R.q by
    have ht : R.hop + 1 < R.q := h.lt
    unfold jump; omega]
  exact Nat.add_mod_right ..

theorem down_iff {a : ℕ} (ha : a < R.q) :
    R.crossesDown (R.up a) = true ↔ R.crossesUp a = true ∧ R.finalTurn a = false := by
  simp only [crossesDown, up, crossesUp, finalTurn, decide_eq_true_eq,
    decide_eq_false_iff_not]
  have j : R.jump = R.hop + 1 := rfl
  have hr := h.lt
  rcases lt_or_ge (a + R.jump) R.q with ha' | ha'
  · rw [Nat.mod_eq_of_lt ha']
    omega
  rw [Nat.mod_eq_sub_mod ha', Nat.mod_eq_of_lt (by omega)]
  omega

end OK

theorem final_up {a : ℕ} (hl : R.finalTurn a = true) : R.crossesUp a = true := by
  have h1 := of_decide_eq_true hl
  unfold crossesUp jump
  exact decide_eq_true (by omega)

variable {R}

theorem OK.down_src {a : ℕ} (h : R.OK) (ha : a < R.q) (hd : R.crossesDown (R.up a) = false) :
    R.crossesUp a = R.finalTurn a := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun hu => Bool.eq_true_of_not_eq_false fun hf =>
    Bool.false_ne_true (hd.symm.trans ((h.down_iff ha).mpr ⟨hu, hf⟩)),
    R.final_up⟩

theorem OK.stationary {a : ℕ} (h : R.OK) (ha : a < R.q) (k : Leg)
    (hx : k.cross R (R.role a k) = false) :
    R.src a k = R.dst a k := by
  cases k with
  | plus => exact hx.symm
  | minus => exact h.down_src ha hx
  | toPlus | toMinus => rfl

theorem OK.crossing {a : ℕ} (h : R.OK) (ha : a < R.q) (k : Leg)
    (hx : k.cross R (R.role a k) = true) :
    (k = .plus ∧ R.src a k = false ∧ R.dst a k = true) ∨
    (k = .minus ∧ R.src a k = true ∧ R.dst a k = false) := by
  cases k with
  | plus => exact .inl ⟨rfl, rfl, hx⟩
  | minus => exact .inr ⟨rfl, (h.down_iff ha).mp hx⟩
  | toPlus | toMinus => cases hx

end Rotor

/-! ## Program layout -/

namespace Leg

/-- Did the stage in question perform the crossing, and was it a down-crossing? -/
def down (b : Bool) : Leg → Bool
  | .minus => b
  | _ => false

end Leg

namespace Emulation

variable (E : Emulation d A)

/-- Concatenate the stages. -/
def program : Program d A where
  code := (E.stage .plus).prog.code ++ (E.stage .toMinus).prog.code ++
    (E.stage .minus).prog.code ++ (E.stage .toPlus).prog.code

abbrev period := E.program.len

def off : Leg → ℕ
  | .plus => 0
  | .toMinus => (E.stage .plus).len
  | .minus => (E.stage .plus).len + (E.stage .toMinus).len
  | .toPlus => (E.stage .plus).len + (E.stage .toMinus).len + (E.stage .minus).len

def pc (k : Leg) (i : ℕ) := E.off k + i

def leg (p : ℕ) : Leg :=
  if p < E.off .toMinus then .plus
  else if p < E.off .minus then .toMinus
  else if p < E.off .toPlus then .minus
  else .toPlus

def pos (p : ℕ) : ℕ := p - E.off (E.leg p)

theorem period_eq : E.period = (E.stage .plus).len + (E.stage .toMinus).len +
    (E.stage .minus).len + (E.stage .toPlus).len := by
  simp only [period, program, Program.len, List.length_append]

theorem off_add_le (k : Leg) : E.off k + (E.stage k).len ≤ E.period := by
  rw [period_eq]
  cases k <;> dsimp only [off] <;> omega

theorem pc_lt {k : Leg} {i : ℕ} (hi : i < (E.stage k).len) : E.pc k i < E.period :=
  (Nat.add_lt_add_left hi _).trans_le (E.off_add_le k)

theorem leg_bounds {p : ℕ} (hp : p < E.period) :
    E.off (E.leg p) ≤ p ∧ p < E.off (E.leg p) + (E.stage (E.leg p)).len := by
  unfold leg
  rw [period_eq] at hp
  split
  · rw [off, Nat.zero_add]; exact ⟨Nat.zero_le _, by assumption⟩
  rename_i hp1
  split
  · exact ⟨le_of_not_gt hp1, by assumption⟩
  rename_i hp2
  split
  · exact ⟨le_of_not_gt hp2, by assumption⟩
  rename_i hp3
  exact ⟨le_of_not_gt hp3, hp⟩

theorem pc_rep {p : ℕ} (hp : p < E.period) :
    ∃ k i, i < (E.stage k).len ∧ p = E.pc k i := by
  let k := E.leg p
  obtain ⟨h1, h2⟩ := E.leg_bounds hp
  refine ⟨k, p - E.off k, ?_, (Nat.add_sub_of_le h1).symm⟩
  dsimp only [k]
  omega

theorem leg_pc {k : Leg} {i : ℕ} (hi : i < (E.stage k).len) : E.leg (E.pc k i) = k := by
  cases k <;> dsimp only [leg, pc, off]
  · rw [Nat.zero_add, ite_eq_left hi]
  · rw [ite_eq_right (by omega), ite_eq_left (Nat.add_lt_add_left hi _)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (Nat.add_lt_add_left hi _)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem pos_pc {k : Leg} {i : ℕ} (hi : i < (E.stage k).len) : E.pos (E.pc k i) = i := by
  rw [pos, leg_pc E hi, pc, Nat.add_sub_cancel_left]

private theorem lookup_right {α : Type} (xs ys : List α) (i : ℕ) :
    (xs ++ ys)[xs.length + i]? = ys[i]? := by
  rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

theorem pulse_pc (blank : A) {k : Leg} {i : ℕ} (hi : i < (E.stage k).len) :
    E.program.pulse blank (E.pc k i) = (E.stage k).prog.pulse blank i := by
  unfold Program.pulse
  refine congrArg (fun x => Option.getD x (Pulse.skip d blank)) ?_
  cases k <;> simp only [program, pc, off, List.append_assoc, Stage.len, Program.len, Nat.add_assoc]
  · rw [Nat.zero_add]; exact List.getElem?_append_left hi
  · rw [lookup_right]; exact List.getElem?_append_left hi
  · rw [lookup_right, lookup_right]; exact List.getElem?_append_left hi
  · rw [lookup_right, lookup_right, lookup_right]

def time (a : ℕ) (k : Leg) (i : ℕ) := a * E.period + E.pc k i

def len := E.rotor.q * E.period

theorem time_lt {a i : ℕ} {k : Leg} (ha : a < E.rotor.q)
    (hi : i < (E.stage k).len) : E.time a k i < E.len := by
  calc
    _ < a * E.period + E.period := Nat.add_lt_add_left (E.pc_lt hi) _
    _ = (a + 1) * E.period := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ ha

theorem time_succ (a k i) : E.time a k i + 1 = E.time a k (i + 1) := rfl

theorem time_rep {t : ℕ} (ht : t < E.len) :
    ∃ a k i, a < E.rotor.q ∧ i < (E.stage k).len ∧ t = E.time a k i := by
  have hp : 0 < E.period := Nat.pos_of_mul_pos_left ((Nat.zero_le t).trans_lt ht)
  obtain ⟨k, i, hi, he⟩ := E.pc_rep (Nat.mod_lt t hp)
  refine ⟨t / E.period, k, i, (Nat.div_lt_iff_lt_mul hp).mpr ht, hi, ?_⟩
  rw [time, ← he, Nat.div_add_mod']

theorem div_time (a : ℕ) {i : ℕ} {k : Leg} (hi : i < (E.stage k).len) :
    E.time a k i / E.period = a := by
  have hp : 0 < E.period := lt_of_le_of_lt (Nat.zero_le _) (E.pc_lt hi)
  rw [time, mul_comm a, Nat.mul_add_div hp, Nat.div_eq_of_lt (E.pc_lt hi), Nat.add_zero]

theorem mod_time (a : ℕ) {i : ℕ} {k : Leg} (hi : i < (E.stage k).len) :
    E.time a k i % E.period = E.pc k i := by
  rw [time, mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt (E.pc_lt hi)]

/-! ## Bridge -/

section

def locate {X : Type} (t : ℕ) (f : ℕ → Leg → ℕ → X) : X :=
  f (t / E.period) (E.leg (t % E.period)) (E.pos (t % E.period))

theorem locate_time {X : Type} (a : ℕ) {k : Leg} {i : ℕ} (hi : i < (E.stage k).len)
    (f : ℕ → Leg → ℕ → X) :
    E.locate (E.time a k i) f = f a k i := by
  rw [locate, E.div_time a hi, E.mod_time a hi, E.pos_pc hi, E.leg_pc hi]

def crossing (a : ℕ) (k : Leg) : Bool := k.cross E.rotor (E.rotor.role a k)

def due (a : ℕ) (k : Leg) : Bool := k.down (E.crossing a k)

def side (a : ℕ) (k : Leg) (i : ℕ) : Bool :=
  if i ≤ (E.stage k).hit then E.rotor.src a k else E.rotor.dst a k

variable (M : Mealy K A)

/-- At a given local time of a given stage; parameter `b` chooses
which entering state to use. Defined also at final stage time, with
program counter reduced modulo one turn's length. -/
def state (a : ℕ) (k : Leg) (i : ℕ) (b : Bool) (x : State) : State :=
  (E.pc k i % E.period, (E.stage k).snap (if b then M.step x else x) (E.rotor.role a k) i)

/-- Iterating `M` for one child step on parent. -/
def bridge : Bridge where
  len := E.len
  snap t x :=
    if t = E.len then E.state M 0 .plus 0 true x
    else E.locate t fun a k i => E.state M a k i (E.rotor.src a k) x
  flip t := if t = E.len then true else E.locate t E.side
  across t := E.locate t fun a k _ => E.rotor.src a k && !E.crossing a k
  charge t x := E.locate t fun a k i => E.state M a k i (E.due a k) x

variable {a i : ℕ} {k : Leg}

theorem snap_time (ha : a < E.rotor.q) (hi : i < (E.stage k).len) (x) :
    (E.bridge M).snap (E.time a k i) x = E.state M a k i (E.rotor.src a k) x := by
  dsimp only [bridge]
  rw [ite_eq_right (E.time_lt ha hi).ne, E.locate_time a hi]

theorem flip_time (ha : a < E.rotor.q) (hi : i < (E.stage k).len) :
    (E.bridge M).flip (E.time a k i) = E.side a k i := by
  dsimp only [bridge]
  rw [ite_eq_right (E.time_lt ha hi).ne, E.locate_time a hi]

theorem across_time (a) (hi : i < (E.stage k).len) :
    (E.bridge M).across (E.time a k i) = (E.rotor.src a k && !E.crossing a k) := by
  dsimp only [bridge]
  rw [E.locate_time a hi]

theorem charge_time (a) (hi : i < (E.stage k).len) (x) :
    (E.bridge M).charge (E.time a k i) x = E.state M a k i (E.due a k) x := by
  dsimp only [bridge]
  rw [E.locate_time a hi]

theorem snap_len (x : State) :
    (E.bridge M).snap E.len x = E.state M 0 .plus 0 true x := ite_eq_left rfl

theorem flip_len : (E.bridge M).flip E.len = true := ite_eq_left rfl

theorem time_zero : E.time 0 .plus 0 = 0 := by
  rw [time, Nat.zero_mul]; rfl

theorem state_of_lt (a) (hi : i < (E.stage k).len) (b) (x) : E.state M a k i b x =
    (E.pc k i, (E.stage k).snap (if b then M.step x else x) (E.rotor.role a k) i) := by
  rw [state, Nat.mod_eq_of_lt (E.pc_lt hi)]

end

/-- Parent machine for m bits per segment. -/
abbrev parent (L : Symbols A) (K m : ℕ) := E.program.toMealy K m L.blank

/-! ## Traversal correctness -/

/-- Success hypotheses. -/
structure Sound (M : Mealy K A) (m : ℕ) (L : Symbols A) (T D : ℕ) : Prop where
  child : M.OK D
  emu : E.OK M m L.blank L.rev T (depCost D)

namespace Sound

variable {E} {M : Mealy K A} {m : ℕ} {L : Symbols A} {T D : ℕ}
variable (h : E.Sound M m L T D)
include h

theorem stage_pos (k) : 0 < (E.stage k).len := (h.emu.stage k).ok.pos

theorem period_pos : 0 < E.period := by
  have hp := E.pc_lt (h.stage_pos .plus)
  exact lt_of_le_of_lt (Nat.zero_le _) hp

theorem len_pos : 0 < E.len := Nat.mul_pos h.emu.rotor.q_pos h.period_pos

theorem program_ok : E.program.OK (K * m) := by
  refine ⟨h.period_pos, ?_⟩
  intro g hg
  simp only [program, List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  all_goals exact (h.emu.stage _).ok.all _ hg

theorem flip_start : (E.bridge M).flip 0 = false := by
  rw [← E.time_zero, E.flip_time M h.emu.rotor.q_pos (h.stage_pos _), side, ite_eq_left (Nat.zero_le _)]
  rfl

theorem stop (x : State) :
    (E.bridge M).snap E.len x = (E.bridge M).snap 0 (M.step x) := by
  rw [← E.time_zero, E.snap_time M h.emu.rotor.q_pos (h.stage_pos _), E.snap_len]
  rfl

variable {x : State} {a i : ℕ} {k : Leg}

theorem entry_valid (hx : M.Valid x) (b : Bool) : M.Valid (if b then M.step x else x) := by
  split; exact h.child.step hx; exact hx

theorem state_valid (ha : a < E.rotor.q) (hi : i ≤ (E.stage k).len) (b) (hx : M.Valid x) :
    (E.parent L K m).Valid (E.state M a k i b x) :=
  ⟨Nat.mod_lt _ h.period_pos,
    (h.emu.stage k).size (h.entry_valid hx b) (h.emu.rotor.role_lt ha k) hi⟩

theorem valid (t) (ht : t ≤ E.len) (x) (hx : M.Valid x) :
    (E.parent L K m).Valid ((E.bridge M).snap t x) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [E.snap_len]; exact h.state_valid h.emu.rotor.q_pos (Nat.zero_le _) _ hx
  obtain ⟨a, k, i, ha, hi, rfl⟩ := E.time_rep ht
  rw [E.snap_time M ha hi]
  exact h.state_valid ha hi.le _ hx

theorem charge_valid (t) (ht : t < E.len) (x) (hx : M.Valid x) :
    (E.parent L K m).Valid ((E.bridge M).charge t x) := by
  obtain ⟨a, k, i, ha, hi, rfl⟩ := E.time_rep ht
  rw [E.charge_time M a hi]
  exact h.state_valid ha hi.le _ hx

/-! Glue endpoint formulas for four adjacent stages. -/

private theorem back_after_up (ha : a < E.rotor.q) (hx : M.Valid x) :
    let y := if E.rotor.crossesUp a then M.step x else x
    (if E.rotor.crossesDown (E.rotor.up a) then M.back y else y)
      = if E.rotor.finalTurn a then M.step x else x := by
  dsimp only
  cases hd : E.rotor.crossesDown (E.rotor.up a)
  · rw [h.emu.rotor.down_src ha hd]; rfl
  · obtain ⟨hu, hl⟩ := (h.emu.rotor.down_iff ha).mp hd
    rw [hu, hl]
    exact h.child.back_step hx

private theorem minus_stop (ha : a < E.rotor.q) (hx : M.Valid x) :
    (E.stage .minus).stop (if E.rotor.crossesUp a then M.step x else x) (E.rotor.up a) =
    (E.stage .toPlus).start (if E.rotor.finalTurn a then M.step x else x) (E.rotor.both a) := by
  rw [h.emu.minus (h.entry_valid hx _) (h.emu.rotor.up_lt _)]
  exact congrArg (fun z => (E.stage .toPlus).start z (E.rotor.both a)) (h.back_after_up ha hx)

private theorem endpoint (ha : a < E.rotor.q) (k : Leg) :
    (E.bridge M).flip (E.time a k (E.stage k).len) = E.rotor.dst a k ∧
    ∀ x, M.Valid x → (E.bridge M).snap (E.time a k (E.stage k).len) x =
      E.state M a k (E.stage k).len (E.rotor.src a k) x := by
  have internal (k k' : Leg) (he : E.pc k (E.stage k).len = E.pc k' 0)
      (hs : E.rotor.dst a k = E.rotor.src a k')
      (join : ∀ x, M.Valid x →
        (E.stage k).stop (if E.rotor.src a k then M.step x else x) (E.rotor.role a k)
        = (E.stage k').start (if E.rotor.src a k' then M.step x else x) (E.rotor.role a k')) :
      (E.bridge M).flip (E.time a k (E.stage k).len) = E.rotor.dst a k ∧
      ∀ x, M.Valid x → (E.bridge M).snap (E.time a k (E.stage k).len) x =
        E.state M a k (E.stage k).len (E.rotor.src a k) x := by
    rw [show E.time a k (E.stage k).len = E.time a k' 0 from congrArg (_ + ·) he]
    rw [hs, E.flip_time M ha (h.stage_pos _), side, ite_eq_left (Nat.zero_le _)]
    refine ⟨rfl, fun x hx => ?_⟩
    rw [E.snap_time M ha (h.stage_pos _), state, state, he]
    exact Prod.ext rfl (join x hx).symm
  cases k with
  | plus =>
    exact internal .plus .toMinus (Nat.zero_add _) rfl (fun _ hx => h.emu.plus hx ha)
  | minus => exact internal .minus .toPlus rfl rfl (fun _ hx => h.minus_stop ha hx)
  | toMinus =>
    exact internal .toMinus .minus rfl rfl
      (fun _ hx => h.emu.toMinus (h.entry_valid hx _) (h.emu.rotor.up_lt _))
  | toPlus =>
    have he : E.pc .toPlus (E.stage .toPlus).len = E.period := E.period_eq.symm
    have et : E.time a .toPlus (E.stage .toPlus).len = (a + 1) * E.period := by
      rw [time, he, Nat.succ_mul]
    rw [et]
    have join (x) (hx : M.Valid x) :
        E.state M a .toPlus (E.stage .toPlus).len (E.rotor.src a .toPlus) x =
        E.state M (E.rotor.both a) .plus 0 (E.rotor.finalTurn a) x := by
      rw [state, state, he, Nat.mod_self, show E.pc .plus 0 = 0 from rfl, Nat.zero_mod]
      exact Prod.ext rfl (h.emu.toPlus (h.entry_valid hx _) (h.emu.rotor.both_lt _))
    rcases (show a + 1 ≤ E.rotor.q from ha).eq_or_lt with he | he
    · have hf : E.rotor.finalTurn a = true := decide_eq_true he
      rw [he]
      change (E.bridge M).flip E.len = E.rotor.finalTurn a ∧ _
      rw [hf]
      refine ⟨E.flip_len M, fun x hx => ?_⟩
      rw [join x hx, hf, h.emu.rotor.both_eq, he, Nat.mod_self]
      exact E.snap_len M x
    · have hf : E.rotor.finalTurn a = false := decide_eq_false he.ne
      change (E.bridge M).flip (E.time (a + 1) .plus 0) = E.rotor.finalTurn a ∧ _
      rw [E.flip_time M he (h.stage_pos _), side, ite_eq_left (Nat.zero_le _), hf]
      refine ⟨rfl, fun x hx => ?_⟩
      rw [join x hx, hf, h.emu.rotor.both_eq, Nat.mod_eq_of_lt he]
      exact E.snap_time M he (h.stage_pos .plus) x

private theorem snap_time_le (ha : a < E.rotor.q) (hi : i ≤ (E.stage k).len)
    (hx : M.Valid x) :
    (E.bridge M).snap (E.time a k i) x = E.state M a k i (E.rotor.src a k) x := by
  rcases hi.eq_or_lt with rfl | hi
  · exact (h.endpoint ha k).2 x hx
  exact E.snap_time M ha hi x

theorem flip_time_le (ha : a < E.rotor.q) (hi : i ≤ (E.stage k).len) :
    (E.bridge M).flip (E.time a k i) = E.side a k i := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [side, ite_eq_right (not_le_of_gt (h.emu.stage k).hit_lt)]
    exact (h.endpoint ha k).1
  exact E.flip_time M ha hi

/-! Local and emitted step. -/

omit h in
private theorem inc_eq (P : Mealy K A) {p : ℕ} (hp : p < P.len) :
    P.inc p = (p + 1) % P.len := by
  rcases (show p + 1 ≤ P.len from hp).eq_or_lt with he | hl
  · rw [Mealy.inc, he, ite_eq_right (lt_irrefl _), Nat.mod_self]
  · rw [Mealy.inc, ite_eq_left hl, Nat.mod_eq_of_lt hl]

theorem next (t) (ht : t < E.len) (x) (hx : M.Valid x) :
    (E.parent L K m).step ((E.bridge M).snap t x) = (E.bridge M).snap (t + 1) x := by
  obtain ⟨a, k, i, ha, hi, rfl⟩ := E.time_rep ht
  rw [E.snap_time M ha hi, E.time_succ, h.snap_time_le ha hi hx, E.state_of_lt M a hi]
  apply Prod.ext
  · exact inc_eq _ (E.pc_lt hi)
  · change (E.program.pulse L.blank (E.pc k i)).fwd _ = _
    rw [E.pulse_pc _ hi]
    exact (h.emu.stage k).next (h.entry_valid hx _) (h.emu.rotor.role_lt ha k) hi

private theorem emit_state (ha : a < E.rotor.q) (hi : i < (E.stage k).len) (b)
    (hx : M.Valid x) :
    (E.parent L K m).emit (E.state M a k i b x) =
      if E.crossing a k = true ∧ i = (E.stage k).hit then
        k.out M L.blank L.rev (if b then M.step x else x)
      else L.blank := by
  rw [E.state_of_lt M a hi]
  change (E.program.pulse L.blank (E.pc k i)).cmd _ = _
  rw [E.pulse_pc _ hi]
  exact (h.emu.stage k).cmd (h.entry_valid hx b) (h.emu.rotor.role_lt ha k) hi

omit h in
private theorem jump_same (x : A) (b : Bool) : L.jump x b b = L.blank := by
  cases b <;> rfl

theorem jump (t) (ht : t < E.len) (x) (hx : M.Valid x) :
    (E.parent L K m).emit ((E.bridge M).snap t x) =
      L.jump (M.emit x) ((E.bridge M).flip t) ((E.bridge M).flip (t + 1)) := by
  obtain ⟨a, k, i, ha, hi, rfl⟩ := E.time_rep ht
  rw [E.snap_time M ha hi, E.time_succ, E.flip_time M ha hi, h.flip_time_le ha hi,
    h.emit_state ha hi _ hx, side, side]
  rcases lt_trichotomy i (E.stage k).hit with hl | rfl | hl
  · rw [ite_eq_right (fun hh => hl.ne hh.2), ite_eq_left hl.le, ite_eq_left (Nat.succ_le_of_lt hl),
    jump_same]
  · rw [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self _)]
    by_cases hb : E.crossing a k = true
    · rw [ite_eq_left ⟨hb, rfl⟩]
      rcases h.emu.rotor.crossing ha k hb with ⟨rfl, hs, hd⟩ | ⟨rfl, hs, hd⟩
      · rw [hs, hd]; rfl
      rw [hs, hd]
      change L.rev (M.emit (M.back (M.step x))) = L.rev (M.emit x)
      rw [h.child.back_step hx]
    rw [ite_eq_right (fun hh => hb hh.1), h.emu.rotor.stationary ha k (Bool.eq_false_iff.mpr hb),
      jump_same]
  · rw [ite_eq_right (fun hh => hl.ne' hh.2), ite_eq_right hl.not_ge,
      ite_eq_right (Nat.lt_succ_of_lt hl).not_ge, jump_same]

/-! Accounting. -/

theorem charge_eq (t) (ht : t < E.len) (x) (_hx : M.Valid x) :
    (E.bridge M).snap t x =
      (E.bridge M).charge t (if (E.bridge M).across t then M.step x else x) := by
  obtain ⟨a, k, i, ha, hi, rfl⟩ := E.time_rep ht
  rw [E.snap_time M ha hi, E.charge_time M a hi, E.across_time M a hi, due]
  cases hb : E.crossing a k
  · cases k <;> cases E.rotor.src a _ <;> rfl
  rcases h.emu.rotor.crossing ha k hb with ⟨rfl, hs, -⟩ | ⟨rfl, hs, -⟩ <;> rw [hs] <;> rfl

theorem flip_across (t) (ht : t < E.len) (hb : (E.bridge M).across t = true) :
    (E.bridge M).flip t = true := by
  obtain ⟨a, k, i, ha, hi, rfl⟩ := E.time_rep ht
  rw [E.across_time M a hi, Bool.and_eq_true, Bool.not_eq_true'] at hb
  rw [E.flip_time M ha hi, side, ← h.emu.rotor.stationary ha k hb.2, ite_self]
  exact hb.1

theorem across_blank (t) (ht : t < E.len) (hb : (E.bridge M).across t = true)
    (x) (hx : M.Valid x) :
    (E.parent L K m).emit ((E.bridge M).charge t x) = L.blank := by
  obtain ⟨a, k, i, ha, hi, rfl⟩ := E.time_rep ht
  rw [E.across_time M a hi, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at hb
  rw [E.charge_time M a hi, h.emit_state ha hi _ hx, ite_eq_right (fun hh => hb.2 hh.1)]

end Sound

/-! ## First and last crossings -/

def bar (a : ℕ) := E.time a .plus (E.stage .plus).hit

def first := E.bar (E.rotor.q - E.rotor.jump)

def last := E.bar (E.rotor.q - 1)

theorem bar_mono : Monotone E.bar :=
  fun _ _ hab => Nat.add_le_add_right (Nat.mul_le_mul_right _ hab) _

theorem first_le_last : E.first ≤ E.last :=
  E.bar_mono (Nat.sub_le_sub_left (Nat.succ_pos _) _)

namespace Sound

variable {E} {M : Mealy K A} {m : ℕ} {L : Symbols A} {T D : ℕ}
variable (h : E.Sound M m L T D)
include h

theorem last_lt : E.last < E.len :=
  E.time_lt (Nat.sub_lt h.emu.rotor.q_pos Nat.one_pos) (h.emu.stage _).hit_lt

variable {x : State}

private theorem emit_bar {a : ℕ} (ha : a < E.rotor.q)
    (hc : E.rotor.q ≤ a + E.rotor.jump) (hx : M.Valid x) :
    (E.parent L K m).emit ((E.bridge M).snap (E.bar a) x) = M.emit x := by
  have hb : E.crossing a .plus = true := decide_eq_true hc
  rw [bar, E.snap_time M ha (h.emu.stage _).hit_lt,
    h.emit_state ha (h.emu.stage _).hit_lt _ hx, ite_eq_left ⟨hb, rfl⟩]
  rfl

theorem at_first (hx : M.Valid x) :
    (E.parent L K m).emit ((E.bridge M).snap E.first x) = M.emit x :=
  h.emit_bar (Nat.sub_lt h.emu.rotor.q_pos (Nat.succ_pos _)) (Nat.sub_le_iff_le_add.mp le_rfl) hx

theorem at_last (hx : M.Valid x) :
    (E.parent L K m).emit ((E.bridge M).snap E.last x) = M.emit x := by
  apply h.emit_bar (Nat.sub_lt h.emu.rotor.q_pos Nat.one_pos) _ hx
  unfold Rotor.jump
  omega

private theorem crossing_bounds {a : ℕ} (ha : a < E.rotor.q)
    {k : Leg} (hb : E.crossing a k = true) :
    E.first ≤ E.time a k (E.stage k).hit ∧ E.time a k (E.stage k).hit ≤ E.last := by
  have hu (hu : E.rotor.crossesUp a = true) : E.first ≤ E.bar a :=
    E.bar_mono (Nat.sub_le_iff_le_add.mpr (of_decide_eq_true hu))
  rcases h.emu.rotor.crossing ha k hb with ⟨rfl, -, -⟩ | ⟨rfl, hs, hf⟩
  · exact ⟨hu hb, E.bar_mono (Nat.le_sub_one_of_lt ha)⟩
  constructor
  · refine (hu hs).trans (Nat.add_le_add_left ?_ _)
    dsimp only [pc, off]
    rw [Nat.zero_add]
    exact (h.emu.stage _).hit_lt.le.trans
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  · have han : a + 1 < E.rotor.q :=
      lt_of_le_of_ne ha (of_decide_eq_false hf)
    refine le_trans ?_ (E.bar_mono (Nat.le_sub_one_of_lt han))
    unfold bar time
    rw [Nat.add_one_mul]
    exact (Nat.add_le_add_left (E.pc_lt (h.emu.stage _).hit_lt).le _).trans
      (Nat.le_add_right ..)

theorem outside {t} (ht : t < E.len) (hout : t < E.first ∨ E.last < t)
    (hx : M.Valid x) : (E.parent L K m).emit ((E.bridge M).snap t x) = L.blank := by
  obtain ⟨a, k, i, ha, hi, rfl⟩ := E.time_rep ht
  rw [E.snap_time M ha hi, h.emit_state ha hi _ hx, ite_eq_right]
  rintro ⟨hb, rfl⟩
  have hbounds := h.crossing_bounds ha hb
  exact hout.elim (not_lt_of_ge hbounds.1) (not_lt_of_ge hbounds.2)

theorem silent (hL : L.OK) {t} (ht : t < E.len)
    (hx : M.Valid x) (hs : M.emit x = L.blank) :
    (E.parent L K m).emit ((E.bridge M).snap t x) = L.blank := by
  rw [h.jump t ht x hx, hs]
  cases (E.bridge M).flip t <;> cases (E.bridge M).flip (t + 1) <;>
    first | rfl | exact hL.rev_blank

end Sound

/-! ## Hatch journal -/

/-- Expand a child journal through one layer. -/
def expand (M : Mealy K A) (j : Journal) : Journal where
  len := j.len * E.len
  snap t := (E.bridge M).snap (t % E.len) (j.snap (t / E.len))
  first := j.first * E.len + E.first
  last := j.last * E.len + E.last

namespace Sound

variable {E} {M : Mealy K A} {m : ℕ} {L : Symbols A} {T D : ℕ}
variable (h : E.Sound M m L T D)
include h

private theorem snap_expand (j : Journal) (i) {t} (ht : t < E.len) :
    (E.expand M j).snap (i * E.len + t) = (E.bridge M).snap t (j.snap i) := by
  dsimp only [expand]
  rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt ht,
    Nat.mul_add_div h.len_pos, Nat.div_eq_of_lt ht, Nat.add_zero]

theorem expand_start (j : Journal) :
    (E.expand M j).snap 0 = (E.bridge M).snap 0 (j.snap 0) := by
  simpa only [Nat.zero_mul, Nat.add_zero] using h.snap_expand j 0 h.len_pos

theorem expand_end (j : Journal) :
    (E.expand M j).snap (E.expand M j).len = (E.bridge M).snap 0 (j.snap j.len) := by
  rw [show (E.expand M j).len = j.len * E.len + 0 by rfl, h.snap_expand _ _ h.len_pos]

omit h in
private theorem lt_block {i j s t e : ℕ} (h : i < j) (hs : s < e) :
    i * e + s < j * e + t := by
  calc
    _ < i * e + e := Nat.add_lt_add_left hs _
    _ = (i + 1) * e := (Nat.succ_mul ..).symm
    _ ≤ j * e := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right ..

omit h in
private theorem block_lt {i j s t e : ℕ} (ht : t < e) (h : i * e + s < j * e + t) :
    i < j ∨ s < t := by
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact .inl lt
  · exact .inr (Nat.lt_of_add_lt_add_left h)
  exact False.elim (h.not_gt (lt_block gt ht))

private theorem expand_rep {j : Journal} {t} (ht : t < (E.expand M j).len) :
    ∃ i s, i < j.len ∧ s < E.len ∧ t = i * E.len + s :=
  ⟨_, _, (Nat.div_lt_iff_lt_mul h.len_pos).mpr ht, Nat.mod_lt _ h.len_pos,
    (Nat.div_add_mod' ..).symm⟩

theorem expand_ok (hL : L.OK) {j} (hj : Journal.OK j M L.blank L.hatch) :
    (E.expand M j).OK (E.parent L K m) L.blank L.hatch := by
  have hff := E.first_le_last.trans_lt h.last_lt
  have hf := hj.first_le.trans_lt hj.last_lt
  have he : (E.expand M j).first ≤ (E.expand M j).last :=
    Nat.add_le_add (Nat.mul_le_mul_right _ hj.first_le) E.first_le_last
  have hl : (E.expand M j).last < (E.expand M j).len :=
    lt_block (t := 0) hj.last_lt h.last_lt
  refine ⟨?_, ?_, he, hl, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [h.expand_end]
      exact h.valid _ (Nat.zero_le _) _ (hj.valid _ le_rfl)
    obtain ⟨i, s, hi, hs, rfl⟩ := h.expand_rep ht
    rw [h.snap_expand _ _ hs]
    exact h.valid _ hs.le _ (hj.valid _ hi.le)
  · intro t ht
    obtain ⟨i, s, hi, hs, rfl⟩ := h.expand_rep ht
    rw [h.snap_expand _ _ hs, h.next _ hs _ (hj.valid _ hi.le), Nat.add_assoc]
    rcases (show s + 1 ≤ E.len from hs).eq_or_lt with he | hs'
    · rw [he, h.stop, hj.next _ hi, ← Nat.succ_mul]
      exact (h.snap_expand j (i + 1) h.len_pos).symm
    rw [h.snap_expand _ _ hs']
  · change (E.parent L K m).emit ((E.expand M j).snap (j.first * E.len + E.first)) = _
    rw [h.snap_expand _ _ hff, h.at_first (hj.valid _ hf.le), hj.at_first]
  · change (E.parent L K m).emit ((E.expand M j).snap (j.last * E.len + E.last)) = _
    rw [h.snap_expand _ _ h.last_lt, h.at_last (hj.valid _ hj.last_lt.le), hj.at_last]
  · intro t ht
    obtain ⟨i, s, hi, hs, rfl⟩ := h.expand_rep (ht.trans (he.trans_lt hl))
    rw [h.snap_expand _ _ hs]
    rcases block_lt hff ht with hi' | hs'
    · exact h.silent hL hs (hj.valid _ hi.le) (hj.before _ hi')
    exact h.outside hs (.inl hs') (hj.valid _ hi.le)
  · intro t ht ht'
    obtain ⟨i, s, hi, hs, rfl⟩ := h.expand_rep ht'
    rw [h.snap_expand _ _ hs]
    rcases block_lt hs ht with hi' | hs'
    · exact h.silent hL hs (hj.valid _ hi.le) (hj.after _ hi' hi)
    exact h.outside hs (.inr hs') (hj.valid _ hi.le)

end Sound
end Emulation
end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask

/-!
## Traversal privacy and locality (§CG.1, §CG.masks)

Completes the `Bridge.OK` contract of `Digital` for one emulation layer.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask
open Finset

variable {K d : ℕ} {A : Type} {G : Type} [AddCommGroup G]

/-! ### Splitting the time sum by pointer position -/

private theorem sum_grid (q p : ℕ) (f : ℕ → G) :
    ∑ t ∈ range (q * p), f t = ∑ j ∈ range p, ∑ a : Fin q, f (a.val * p + j) := by
  rw [sum_comm, Fin.sum_univ_eq_sum_range (fun a => ∑ j ∈ range p, f (a * p + j))]
  induction q with
  | zero => rw [zero_mul, sum_range_zero, sum_range_zero]
  | succ q ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ _ q]

/-- At a fixed stage the entry roles permute the turn indices.
Thus summing over all turns is summing over all roles. -/
private theorem Rotor.OK.sum_role {R : Rotor} (h : R.OK) (k : Leg) (f : ℕ → G) :
    ∑ a : Fin R.q, f (R.role a k) = ∑ b : Fin R.q, f b := by
  let : NeZero R.q := ⟨h.q_pos.ne'⟩
  have up : ∑ a : Fin R.q, f (R.up a) = ∑ b : Fin R.q, f b :=
    Equiv.sum_comp (Equiv.addRight (⟨R.jump, h.lt⟩ : Fin R.q)) (fun b => f b.val)
  cases k with
  | plus => rfl
  | minus | toMinus => exact up
  | toPlus =>
    change ∑ a : Fin R.q, f (R.both a) = _
    simp only [h.both_eq]
    have h1 : 1 < R.q := lt_of_le_of_lt (Nat.succ_pos _) h.lt
    exact Equiv.sum_comp (Equiv.addRight (⟨1, h1⟩ : Fin R.q)) (fun b => f b.val)

/-! ### Privacy per stage population -/

namespace Stage.OK

private def populationEquiv (q : ℕ) (cross : ℕ → Bool) (b : Bool) :
    {r : Fin q // cross r = b} ≃ {r : ℕ // r < q ∧ cross r = b} where
  toFun r := ⟨r.val.val, r.val.isLt, r.property⟩
  invFun r := ⟨⟨r.val, r.property.1⟩, r.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {M : Mealy K A} {S : Stage d A} {m q T cost : ℕ}
variable {blank : A} {cross : ℕ → Bool} {out : State → A}
variable (h : S.OK M m q blank cross out T cost) {i : ℕ} (hi : i < S.len)
include h hi

/-- Counts imply equality of sparse contributions: sum over one population. -/
private theorem sum_pop (b : Bool) {x y : State} (hx : M.Valid x) (hy : M.Valid y)
    (hxy : b = true → out x = out y)
    {f : ℕ → G} (hf : Sparse K m T f) :
    ∑ r : {r : Fin q // cross r = b}, f (S.snap x r.val i)
      = ∑ r : {r : Fin q // cross r = b}, f (S.snap y r.val i) := by
  induction hf with
  | atom s hs dep =>
    obtain ⟨σ, hσ⟩ := h.counts i hi s hs b x y hx hy hxy
    let e := populationEquiv q cross b
    refine (sum_congr rfl ?_).trans
      (Equiv.sum_comp (e.trans (σ.trans e.symm)) _)
    intro r _
    have hr := (σ (e r)).property.1
    exact dep (h.size hx r.val.isLt hi.le) (h.size hy hr hi.le) (hσ (e r))
  | add _ _ ih1 ih2 => rw [sum_add_distrib, sum_add_distrib, ih1, ih2]

private theorem sum_stage {x y : Bool → State}
    (hx : ∀ b, M.Valid (x b)) (hy : ∀ b, M.Valid (y b)) (hxy : out (x true) = out (y true))
    {f : Bool → ℕ → G} (hf : ∀ b, Sparse K m T (f b)) :
    ∑ r : Fin q, f (cross r) (S.snap (x (cross r)) r i)
      = ∑ r : Fin q, f (cross r) (S.snap (y (cross r)) r i) := by
  let π (r : Fin q) := cross r
  rw [← Fintype.sum_fiberwise π, ← Fintype.sum_fiberwise π
    (fun r => f (cross r) (S.snap (y (cross r)) r i))]
  refine sum_congr rfl fun b _ => ?_
  have ht := h.sum_pop hi b (hx b) (hy b) (by rintro rfl; exact hxy) (hf b)
  refine (sum_congr rfl ?_).trans (ht.trans (sum_congr rfl ?_))
  · intro r _
    rw [show cross r.val = b from r.property]
  · intro r _
    rw [show cross r.val = b from r.property]

end Stage.OK

/-! ### Charges sum by pointer position -/

namespace Emulation

/-- Paid side at a stage instant, given its population bit.
False unless the stage performs a crossing; then, for down-crossing,
true through the hit tick, and for up-crossing true strictly after hitting. -/
private def flag (E : Emulation d A) (k : Leg) (i : ℕ) (b : Bool) : Bool :=
  if i ≤ (E.stage k).hit then k.down b else b && !k.down b

namespace Sound

variable {E : Emulation d A} {M : Mealy K A} {m : ℕ} {L : Symbols A} {T D : ℕ}
variable (h : E.Sound M m L T D) {x y : State} {k : Leg} {a i : ℕ}
include h

private theorem paid_time (ha : a < E.rotor.q) (hi : i < (E.stage k).len) :
    (E.bridge M).paid (E.time a k i) = E.flag k i (E.crossing a k) := by
  rw [Bridge.paid, E.across_time M a hi, E.flip_time M ha hi, side, flag]
  cases hb : E.crossing a k
  · rw [← h.emu.rotor.stationary ha k hb, ite_self, show k.down false = false by cases k <;> rfl]
    rw [Bool.false_and, ite_self]
    cases E.rotor.src a k <;> rfl
  rcases h.emu.rotor.crossing ha k hb with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
    rw [h1, h2] <;> rfl

private theorem out_due (hx : M.Valid x) (hy : M.Valid y) (hxy : M.emit x = M.emit y)
    (k : Leg) :
    k.out M L.blank L.rev (if k.down true then M.step x else x) =
    k.out M L.blank L.rev (if k.down true then M.step y else y) := by
  cases k with
  | plus => exact hxy
  | minus =>
    change L.rev (M.emit (M.back (M.step x))) = L.rev (M.emit (M.back (M.step y)))
    rw [h.child.back_step hx, h.child.back_step hy, hxy]
  | toPlus | toMinus => rfl

theorem privacy (H : Bool → State → G)
    (hs : ∀ b, (E.parent L K m).Local T (H b))
    (hx : M.Valid x) (hy : M.Valid y) (hxy : M.emit x = M.emit y) :
    ∑ t ∈ range E.len, H ((E.bridge M).paid t) ((E.bridge M).charge t x) =
    ∑ t ∈ range E.len, H ((E.bridge M).paid t) ((E.bridge M).charge t y) := by
  rw [len, sum_grid, sum_grid]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨k, i, hi, rfl⟩ := E.pc_rep (mem_range.mp hp)
  let f (b : Bool) (n : ℕ) := H (E.flag k i b) (E.pc k i, n)
  let enter (x : State) (b : Bool) := if k.down b then M.step x else x
  let read (x : State) (r : ℕ) :=
    f (k.cross E.rotor r) ((E.stage k).snap (enter x (k.cross E.rotor r)) r i)
  have he (z : State) :
      ∑ a : Fin E.rotor.q, H ((E.bridge M).paid (E.time a k i))
        ((E.bridge M).charge (E.time a k i) z) =
      ∑ r : Fin E.rotor.q, read z r := by
    refine (sum_congr rfl ?_).trans (h.emu.rotor.sum_role k (read z))
    intro a _
    rw [h.paid_time a.isLt hi, E.charge_time M a hi, E.state_of_lt M a hi]
    rfl
  refine (he x).trans (Eq.trans ?_ (he y).symm)
  exact (h.emu.stage k).sum_stage (x := enter x) (y := enter y) (f := f) hi
    (fun _ => h.entry_valid hx _) (fun _ => h.entry_valid hy _)
    (h.out_due hx hy hxy k) (fun b => hs _ _ (E.pc_lt hi))

end Sound
end Emulation

/-! ### Locality

Control spread of support when reading a parent-stage snapshot.
-/

namespace Stage.OK

variable {M : Mealy K A} {S : Stage d A} {m q T cost : ℕ}
variable {blank : A} {cross : ℕ → Bool} {out : State → A}

private theorem sparse_snap
    (h : S.OK M m q blank cross out T cost)
    {a i} (ha : a < q) (hi : i < S.len)
    {f : ℕ → G} {w} (hf : Sparse K m w f) :
    M.Local (w * cost) (fun x => f (S.snap x a i)) := by
  intro p hp
  refine hf.comp (fun x => S.snap (p, x) a i)
    (fun _ hx => h.size ⟨hp, hx⟩ ha hi.le) ?_
  intro s hs
  choose t ht he using h.locality i hi a ha p hp
  refine ⟨s.biUnion t, ?_, ?_⟩
  · exact (card_biUnion_le_card_mul s t cost (fun j _ => ht j)).trans (Nat.mul_le_mul_right _ hs)
  · intro x y hx hy hw j hj hj'
    exact he (seg hj) hx hy
      (hw.mono (fun _ hx => mem_biUnion.mpr ⟨_, hj', hx⟩)) hj (mem_singleton_self _)

end Stage.OK

namespace Mealy

theorem Local.mono {M : Mealy K A} {w v} {f : State → G}
    (hf : M.Local w f) (hw : w ≤ v) : M.Local v f :=
  fun _ hp => (hf _ hp).mono hw

theorem Local.step {M : Mealy K A} {w D} {f : State → G}
    (hf : M.Local w f) (h : M.OK D) : M.Local (D + w) (fun x => f (M.step x)) := by
  intro p hp
  refine (hf (M.inc p) (inc_lt hp)).comp (fun x => M.fwd (p, x))
    (fun _ hx => h.size_fwd ⟨hp, hx⟩) ?_
  intro s hs
  refine ⟨M.dep p ∪ s, ?_, ?_⟩
  · exact (card_union_le ..).trans (Nat.add_le_add (h.card_dep hp) hs)
  · exact fun _ _ hx hy he => h.fwd_dep hp hx hy he

end Mealy

namespace Emulation.Sound

private theorem spread (D w) : D + w * depCost D ≤ bridgeSpread D w := by
  rw [depCost, bridgeSpread, Nat.mul_add _ w, Nat.mul_one, Nat.add_comm D, Nat.mul_comm w]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) (by omega)

variable {E : Emulation d A} {M : Mealy K A} {m : ℕ} {L : Symbols A} {T D : ℕ}
variable (h : E.Sound M m L T D)
include h

private theorem state_local {a i k} (ha : a < E.rotor.q) (hi : i < (E.stage k).len)
    {H : State → G} {w} (hs : (E.parent L K m).Local w H) (b : Bool) :
    M.Local (bridgeSpread D w) (fun x => H (E.state M a k i b x)) := by
  simp only [E.state_of_lt M a hi]
  have hh := (h.emu.stage k).sparse_snap (h.emu.rotor.role_lt ha k) hi
    (hs (E.pc k i) (E.pc_lt hi))
  cases b
  · exact hh.mono ((Nat.le_add_left ..).trans (spread D w))
  · exact (hh.step h.child).mono (spread D w)

theorem bridge_ok :
    (E.bridge M).OK L (E.parent L K m) M T D where
  pos := h.len_pos
  valid := h.valid
  next := h.next
  stop x _ := h.stop x
  flip_start := h.flip_start
  flip_stop := E.flip_len M
  jump := h.jump
  charge_valid := h.charge_valid
  charge_eq := h.charge_eq
  flip_across := h.flip_across
  across_blank := h.across_blank
  privacy H hs _ _ hx hy hxy := h.privacy H hs hx hy hxy
  pull H w hs t ht := by
    obtain ⟨a, k, i, ha, hi, rfl⟩ := E.time_rep ht
    simp only [E.charge_time M a hi, E.snap_time M ha hi]
    exact ⟨h.state_local ha hi hs _, h.state_local ha hi hs _⟩

end Emulation.Sound
end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask
