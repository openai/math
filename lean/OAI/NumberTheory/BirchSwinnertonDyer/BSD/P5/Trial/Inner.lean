module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Route
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Error

/-!
# Inner loop of the trial

Repeatedly pulse, apply the inner jump operator, and reduce to the
same task with smaller cutoff. Here the goal is not yet to reproduce
sections; instead to reproduce the result of many jumps. We bound
errors (terminal omission, plus errors from pulses) and track the
number of layers of the computation via work.

The last lemma is a similar, simpler recursion for extending a prefix;
it is for later use, to restore a flag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

variable {C : Type*} [Category* C] [Preadditive C] {K : Kit C}

namespace Accelerator

/-- Goal, the action of the M-product. -/
abbrev run (P : Accelerator K) (x : K.Axis) (r : Route) (n : ℕ) (p z : ℝ) :=
  P.many x r.step p z n

variable (P : Accelerator K) (x : K.Axis)

theorem run_zero (r : Route) (p z : ℝ) : P.run x r 0 p z = 𝟙 _ := by
  rw [run, many]

theorem run_succ (r : Route) (n : ℕ) (p z : ℝ) :
    P.run x r (n + 1) p z = P.M x (r.step 0) p z ≫ P.run x r.tail n p z := by
  induction n with
  | zero => simp only [run, many, Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [run, many]
    change P.run x r (n + 1) p z ≫ _ = _
    rw [ih, Category.assoc, run, run, many]
    rfl

namespace Laws
variable [Price C] {P}

theorem run_tail (h : P.Laws) (r : Route) (n : ℕ) {p q z} (hpq : p ≤ q) (hqz : q ≤ z) :
    K.crop x q z p z ≫ P.run x r n p z = P.run x r n q z ≫ K.crop x q z p z := by
  induction n generalizing r with
  | zero => rw [run_zero, run_zero, Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [run_succ, run_succ, ← Category.assoc, h.tail x (r.pos 0) hpq hqz, Category.assoc,
      ih, Category.assoc]

theorem send (h : P.Laws) (laws : K.Laws) (r : Route) (n : ℕ) {c U : ℝ}
    (hc : r.a 0 ≤ c) (hU : r.total P.toMotor n ≤ U)
    {b : K.Bg} {p z} (hp : p ≤ K.mass b) (hpz : p ≤ z) :
    K.Sends (P.run x r n p z) (K.V x b (r.a 0) p z) (K.V x (K.bump b U) c p z) := by
  induction n generalizing r b U with
  | zero =>
    have hU0 := (r.total_nonneg ..).trans hU
    rw [run_zero]
    exact Obs.Sends.id.mono_right ((laws.cutoff x (r.apos 0) hc hp hpz).trans
      (laws.increase x ((r.apos 0).trans_le hc) hU0 hp hpz))
  | succ n ih =>
    let s := P.shift (r.step 0)
    have lowered := h.lowers x (r.pos 0) hp hpz
    rw [r.next_tail] at lowered
    have left : p ≤ K.mass (K.bump b s) := by
      rw [laws.mass_bump]
      exact le_add_of_le_of_nonneg hp (P.shift_pos (r.pos 0)).le
    have hu : r.tail.total P.toMotor n ≤ U - s := by
      rwa [r.total_succ, ← le_sub_iff_add_le] at hU
    have tail := ih r.tail ((r.le_start 1).trans hc) hu left
    rw [laws.bump_add, add_sub_cancel] at tail
    rw [run_succ]
    exact lowered.comp tail

end Laws
end Accelerator

namespace Desk
variable [Price C]

/-- Pointwise assumptions for the inner loop. -/
structure Inner (P : Accelerator K) (D : Desk K) (B : ℝ) : Prop extends D.Basics B where
  acc : P.Laws
  ticket {s p z} : P.Fits D.v s → p ≤ z → |p| ≤ exp D.v → |z| ≤ exp D.v →
    D.Ticket (P.M D.x s p z) 1

variable {P : Accelerator K} {D : Desk K} {B : ℝ} {r : Route} {n : ℕ}
variable {b : K.Bg} {p t z c U : ℝ}

namespace Inner

variable (h : D.Inner P B)
include h

theorem run_ticket (hr : r.Fits P.toMotor D.v B n)
    (hpz : p ≤ z) (hp : |p| ≤ exp D.v) (hz : |z| ≤ exp D.v) :
    D.Ticket (P.run D.x r n p z) (n + 1) := by
  induction n generalizing r with
  | zero =>
    rw [P.run_zero, Nat.cast_zero, zero_add, ← (K.band D.x).crop_id]
    exact h.crop hp hz hp hz
  | succ n ih =>
    rw [P.run_succ, Nat.cast_succ, add_comm (_ + 1)]
    exact (h.ticket (hr.step 0 (by omega)) hpz hp hz).comp (ih hr.tail)

omit h
/-- Start zone and reserves in finite shift and band duration. -/
structure Room (P : Accelerator K) (D : Desk K) (B : ℝ) (r : Route) (n : ℕ) (b : K.Bg)
    (p t z c U : ℝ) : Prop where
  fits : r.Fits P.toMotor D.v B n
  zone : K.Zone D.v B b (r.a 0) p z
  enough : K.mass b + U + r.a 0 ≤ t
  tz : t ≤ z
  shift : r.total P.toMotor n ≤ U
  budget : K.size b + U ≤ exp D.v
  cutoff : r.a 0 ≤ c

local notation "q" => K.mass b - r.a 0
local notation "s" => P.shift (r.step 0)
local notation "Ready" => Room P D B r n b p t z c U
local notation "Here" => Room P D B r (n + 1) b p t z c U

omit [Price C] in
private theorem Room.nonneg (d : Ready) : 0 ≤ U := (r.total_nonneg ..).trans d.shift

omit [Price C] in
private theorem Room.qt (d : Ready) : q ≤ t := by
  linarith only [d.enough, d.nonneg, r.apos 0]

omit [Price C] in
private theorem Room.tail (d : Here) :
    Room P D B r.tail n (K.bump b s) q t z c (U - s) := by
  have hu := d.shift
  rw [r.total_succ, ← le_sub_iff_add_le] at hu
  have h₀ : 0 ≤ U - s := (r.tail.total_nonneg ..).trans hu
  have hs : 0 < s := P.shift_pos (r.pos 0)
  have hnext : r.tail.a 0 ≤ r.a 0 := r.le_start 1
  have he : K.mass (K.bump b s) + (U - s) + r.tail.a 0 ≤ t := by
    rw [D.laws.mass_bump]
    linarith only [d.enough, hnext]
  have hb : K.size (K.bump b s) + (U - s) ≤ exp D.v := by
    have h := D.laws.size_bump b s
    rw [abs_of_pos hs] at h
    linarith only [d.budget, h]
  have hw : K.mass (K.bump b s) - q = r.a 0 + s := by rw [D.laws.mass_bump]; ring
  refine ⟨d.fits.tail, ?_, he, d.tz, hu, hb, hnext.trans d.cutoff⟩
  refine
    { cutoff := d.fits.tail.start
      inv := d.fits.tail.first
      bg := (le_add_of_nonneg_right h₀).trans hb
      left := d.zone.split
      right := d.zone.right
      pos := r.apos 1
      lo := ?_
      hi := hw.le.trans d.fits.width_inner
      long := by linarith only [he, h₀, d.tz] }
  rw [hw]
  exact (r.twice 0).trans (le_add_of_nonneg_right hs.le)

include h

private theorem step (d : Here) {w ε : ℝ}
    (next : D.Can (K.crop D.x q z q t)
      (K.V D.x (K.bump b s) (r.tail.a 0) q z)
      (P.run D.x r.tail n q z)
      (K.V D.x (K.bump b U) c q z) w ε) :
    D.Can (K.crop D.x q z q t)
      (K.V D.x b (r.a 0) q z)
      (K.crop D.x q z p z ≫ P.run D.x r (n + 1) p z)
      (K.V D.x (K.bump b U) c p z) (1 + w + 1) ε := by
  have advance := h.acc.lowers D.x (r.pos 0) d.zone.qm d.zone.qz
  rw [r.next_tail] at advance
  have cost := h.ticket (d.fits.step 0 (by omega)) d.qt d.zone.split
    (d.zone.bound (d.zone.pq.trans d.qt) d.tz)
  have widen := D.laws.tail_sends D.x ((r.apos 0).trans_le d.cutoff) d.zone.pq
    (show q ≤ K.mass (K.bump b U) by
      rw [D.laws.mass_bump]
      exact d.zone.qm.trans (le_add_of_nonneg_right d.nonneg))
    d.zone.qz
  rw [h.acc.run_tail D.x _ _ d.zone.pq d.zone.qz, P.run_succ]
  exact (next.pre cost (h.acc.shorten D.x (r.pos 0) d.qt d.tz) advance).post
    (h.crop d.zone.split d.zone.right d.zone.left d.zone.right) widen

/-- Inner loop. Solve for an arbitrary route, with the reserves in `Room`.
Uses at most `16 * (n+1)` units of work. -/
theorem can (d : Ready) :
    D.Can (K.crop D.x p z p t)
      (K.V D.x b (r.a 0) p z)
      (P.run D.x r n p z)
      (K.V D.x (K.bump b U) c p z)
      (16 * (n + 1))
      (2 * K.r * r.a n + (n + 1) * (2 * exp (-D.v))) := by
  induction n generalizing b p r U with
  | zero =>
    refine (h.toBasics.reduce d.zone d.qt d.tz
      (h.run_ticket d.fits d.zone.pz d.zone.left d.zone.right)
      (h.acc.send D.x D.laws _ _ d.cutoff d.shift d.zone.pm d.zone.pz)
      (Basics.terminal_tail d.zone)).mono (by norm_num) (by simp only [Nat.cast_zero]; linarith)
  | succ n ih =>
    have next := ih d.tail
    rw [D.laws.bump_add, add_sub_cancel] at next
    refine (h.toBasics.reduce d.zone d.qt d.tz
      (h.run_ticket d.fits d.zone.pz d.zone.left d.zone.right)
      (h.acc.send D.x D.laws _ _ d.cutoff d.shift d.zone.pm d.zone.pz)
      (h.step d next)).mono ?_ ?_
    · rw [Nat.cast_succ, ← le_sub_iff_add_le]
      exact max_le (by linarith) (by linarith)
    · rw [Nat.cast_succ, show r.tail.a n = r.a (n + 1) from rfl]
      linarith

end Inner

/-- Approximate impulse extending the full prefix. -/
theorem Basics.full (h : D.Basics B) {Q : Motor} (hr : r.Fits Q D.v B n)
    (s : K.Zone D.v B b (r.a 0) p z) :
    D.Extends (K.crop D.x p z p (K.mass b)) (K.V D.x b (r.a 0) p z)
      (16 * (n + 1)) (K.r * r.a n + (n + 1) * exp (-D.v)) := by
  induction n generalizing r p with
  | zero =>
    exact (h.extend s s.pos le_rfl (h.fill s)).mono (by norm_num)
      (by rw [Nat.cast_zero]; linarith)
  | succ n ih =>
    have hnext : r.tail.a 0 ≤ r.a 0 := r.le_start 1
    have zone : K.Zone D.v B b (r.tail.a 0) (K.mass b - r.a 0) z :=
      { cutoff := hr.tail.start
        inv := hr.tail.first
        bg := s.bg
        left := s.split
        right := s.right
        pos := r.apos 1
        long := by linarith only [s.long, hnext]
        lo := by rw [sub_sub_cancel]; exact r.twice 0
        hi := by
          rw [sub_sub_cancel]
          exact (le_add_of_nonneg_right (Q.h_pos (r.pos 0)).le).trans hr.width_outer }
    rw [Nat.cast_succ]
    refine (h.extend s zone.pos hnext (ih hr.tail zone)).mono (by linarith) ?_
    rw [show r.tail.a n = r.a (n + 1) from rfl]
    linarith

end Desk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
