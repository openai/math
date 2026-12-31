module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Reserve.Atlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Desk

/-!
# Actors in a station

The wave names within one station consist of

* all the payload letters;
* a private mate for each payload letter except the two forming
  the internal pair.

In this file we work with one payload in local coordinates.
We provide its private mates, giving all these waves, still
local. We show good behavior of short words: there's a
large-charge / small-charge dichotomy; in either case the
total momentum stays over the station; the only charge
cancellation is the payload.

This uses two kinds of rational independence, of hub charges
(after rescaling), then of satellites and private charge
differences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Reserve

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZMove

section
open scoped DPrice
open ZoomCalc Plane Det
open scoped ZoomCalc.Tablet

/-! ## Names -/

variable {N : ℕ}

namespace Jig

variable (j : Jig N)

def A : Quire N := .inr j.a
def B : Quire N := .inr j.b

/-- The letter has its own private mate. -/
abbrev Free (i : Quire N) := i ≠ j.A ∧ i ≠ j.B

/-- Private mates. -/
abbrev Extra := {i // j.Free i}

/-- Single-station names. -/
abbrev Actor := Quire N ⊕ j.Extra

def name : j.Actor → Quire N := Sum.elim id Subtype.val

def leadActor : j.Actor → Bool
  | .inl i => decide (i ≠ j.B)
  | .inr _ => false

def mate : j.Actor → j.Actor
  | .inl i => if h : j.Free i then .inr ⟨i, h⟩ else if i = j.A then .inl j.B else .inl j.A
  | .inr u => .inl u

theorem free_hi (k) : j.Free (.inl k) := by simp [Free, A, B]

theorem cases (i : Quire N) : i = j.A ∨ i = j.B ∨ j.Free i := by unfold Free; tauto

theorem leadActor_eq (x : j.Actor) :
    j.leadActor x = true ↔ ∃ i, x=.inl i ∧ i ≠ j.B := by
  cases x <;> simp [leadActor]

theorem mate_A : j.mate (.inl j.A) = .inl j.B := by simp [mate, Free]

theorem mate_free {i} (h : j.Free i) : j.mate (.inl i) = .inr ⟨i, h⟩ := by
  rw [mate, dite_eq_left h]

@[simp] theorem mate_extra (u) : j.mate (.inr u) = .inl u := rfl

namespace Good
variable {j} {t : ℝ} (h : j.Good t)
include h

theorem AB : j.A ≠ j.B := fun e => h.ne (Sum.inr.inj e)

theorem mate_B : j.mate (.inl j.B) = .inl j.A := by simp [mate, Free, h.AB.symm]

theorem involutive : Function.Involutive j.mate := by
  rintro (i|⟨i, k⟩)
  · rcases j.cases i with rfl|rfl|k
    · rw [mate_A, h.mate_B]
    · rw [h.mate_B, mate_A]
    · rw [mate_free j k]; rfl
  · exact j.mate_free k

theorem second (x) : j.leadActor (j.mate x) = !(j.leadActor x) := by
  rcases x with i|u
  · rcases j.cases i with rfl|rfl|k
    · simp [mate_A, leadActor, h.AB]
    · simp [h.mate_B, leadActor, h.AB]
    · simp [mate_free j k, leadActor, k.2]
  · simp [leadActor, u.property.2]

theorem mate_ne (x) : j.mate x ≠ x := by
  intro e; simpa [e] using h.second x

end Good
end Jig

def rank : Quire N → Weight
  | .inl _ => .resHi
  | .inr _ => .resLo

theorem Jig.Good.rank {j : Jig N} {t : ℝ} (h : j.Good t) (x) :
    rank (j.name (j.mate x)) = rank (j.name x) := by
  rcases x with i|u
  · rcases j.cases i with rfl|rfl|k
    · rw [j.mate_A]; rfl
    · rw [h.mate_B]; rfl
    · rw [j.mate_free k]; rfl
  · rfl

theorem rank_team (i : Quire N) : (rank i).team = .reserve := by cases i <;> rfl

/-! ## Orientation

Makers of payloads worked with both signs, but wave representatives
have positive charge. We switch by `opp`.
-/

variable [Zoom]

def pick (e : ℤˣ) (v : Reed) : Reed :=
  if e = 1 then v else v.opp

@[simp] theorem pick_one (v) : pick 1 v = v := by simp [pick]
@[simp] theorem pick_negative (v) : pick (-1) v = v.opp := by
  rw [pick, ite_eq_right (by decide)]

theorem pick_twice (e : ℤˣ) (v) : pick e (pick e v) = v := by
  rcases Int.units_eq_one_or e with rfl|rfl <;> simp [Reed.opp, Reed.spin, Reed.level]

theorem pick_valid (e : ℤˣ) {v : Reed} (h : v.Valid) : (pick e v).Valid := by
  rcases Int.units_eq_one_or e with rfl|rfl
  · rw [pick_one]; exact h
  · rw [pick_negative]
    refine ⟨?_, h.int, h.nonneg⟩
    change -v.spin = 1 ∨ -v.spin = -1
    rcases h.spin with h|h <;> simp [h]

theorem pick_q (e : ℤˣ) (v) : (pick e v).q = sign e * v.q := by
  rcases Int.units_eq_one_or e with rfl|rfl <;> simp [Reed.q, Reed.opp]

theorem pick_coord (e : ℤˣ) (v) : (pick e v).1 = (e : ℤ) • v.1 := by
  rcases Int.units_eq_one_or e with rfl|rfl <;> simp [Reed.opp]

theorem pick_level (e : ℤˣ) (v) : (pick e v).level = v.level := by
  rcases Int.units_eq_one_or e with rfl|rfl <;> simp [Reed.level, Reed.opp]

theorem pick_pitch (e : ℤˣ) (v) :
    Coord.pitch (pick e v).1 = Coord.pitch v.1 := by
  rcases Int.units_eq_one_or e with rfl|rfl
  · rw [pick_one]
  · rw [pick_negative]; exact Coord.pitch_neg _

theorem pick_lifts (e : ℤˣ) : Lifts (pick e) := by
  unfold pick
  split
  · exact .id
  · unfold Reed.opp Reed.spin Reed.level
    zmove []

theorem pick_key (e : ℤˣ) (p : Plane) (v) :
    p.baseKey (pick e v) = (e : ℤ) • p.baseKey v := by
  rcases Int.units_eq_one_or e with rfl|rfl
  · simp
  · simp [div_neg, baseKey, Reed.opp, Reed.q, Reed.B, Reed.spin, Reed.level]

theorem pick_local (e : ℤˣ) (v) (y) :
    pick e (localReed y v) = localReed y (pick e v) := by
  rcases Int.units_eq_one_or e with rfl|rfl
  · simp
  · rw [pick_negative, pick_negative]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    change -(v.B - y * v.q) = -v.B - y * (-v.q)
    ring

variable [Request] [Design] [Forecast] {s : Stage} {j : Jig N}

theorem rank_pole (s : Stage) (i : Quire N) :
    s.pole (rank i) = Couple.fee s := by
  cases i <;> simp [rank, Params.pole, Couple.fee]

namespace Payload

variable (p : Payload s j)

/-- Positive-charge carrier. -/
def solo (i) := pick (orientation i) (p.start i)

/-- Private charge increment. -/
def step (i) := p.c.R * K.real (j.extra i)

def loan (i : Quire N) : Couple where
  q := (p.solo i).q
  r := (p.solo i).q + p.step i
  y := Coord.pitch (p.solo i).1
  z := Couple.above s (Coord.pitch (p.solo i).1) (p.solo i).q ((p.solo i).q + p.step i)
  σ := (p.solo i).spin
  level := (p.solo i).level

def actor : j.Actor → Reed :=
  Sum.elim p.solo (fun u => (p.loan u.val).chord.2)

def point (x : j.Actor) : Coord := (p.actor x).1

def knot : Couple where
  q := (p.c.sat j.a).q
  r := (p.c.sat j.b).q
  y := (p.c.sat j.a).pitch
  z := (p.c.sat j.b).pitch
  σ := -1
  level := 0

theorem solo_right (i) : p.solo (.inr i) = ((p.c.sat i), -1, 0) :=
  pick_one _

theorem actor_high (i : Principal) :
    p.point (.inl (.inl i)) = ((highSign i : ℤ) • p.c.leaf i) :=
  pick_coord _ (p.start _)

theorem actor_low (i) : p.point (.inl (.inr i)) = p.c.sat i :=
  congrArg Prod.fst (p.solo_right i)

theorem actor_level (x) : (p.actor x).level = (p.start (j.name x)).level := by
  rcases x with i|u
  · exact pick_level (orientation i) _
  · exact pick_level (orientation u.val) _

theorem extra_q (u) :
    (p.point (.inr u)).q - (p.point (.inl u.val)).q = p.step u.val :=
  add_sub_cancel_left _ _

theorem recover (i) : pick (orientation i) (p.actor (.inl i)) = p.start i := pick_twice _ _

namespace Ready

variable [Stencil] {p} {t : ℝ} (h : p.Ready t)
include h

theorem solo_pos (i) : 0 < (p.solo i).q := by rw [solo, pick_q]; exact h.signed _

theorem solo_valid (i) : (p.solo i).Valid := pick_valid _ (h.start_valid i)

theorem solo_pitch (i) : Price 0 (Coord.pitch (p.solo i).1) := by
  rw [solo, pick_pitch]
  rcases i with k|i
  · exact (h.ok.leaf_large k).pitch
  · change Price _ (p.c.sat i).pitch
    rw [h.ok.sat_pitch]
    exact h.ok.price_target _

theorem solo_high (k) : Appreciable ((p.solo (.inl k)).q / s.n) := by
  rw [solo, pick_q, mul_div_assoc]
  have e : Appreciable ((p.c.leaf k).q / s.n) :=
    app_near (h.scale k) (scale_diff (h.ok.leaf k).snd s)
  refine Appreciable.mul ⟨_, sign_shadow _, ?_⟩ e
  generalize orientation (N := N) (.inl k) = z
  rcases Int.units_eq_one_or z with rfl|rfl <;> simp

theorem solo_scale (i) : Limited ((p.solo i).q / s.n) := by
  rcases i with k|i
  · exact (h.solo_high k).limited
  · rw [p.solo_right]
    have z : High 0 ((p.c.sat i).q / s.n) := by
      dprice s.weight_pos [(h.ok.sat_app i).price, (n_plus s).toExactPrice]
    exact z.shadows.limited

theorem solo_level (i) : Limited ((p.solo i).level / (p.solo i).q) := by
  rw [show (p.solo i).level = _ from pick_level _ (p.start i)]
  rcases i with k|i
  · exact ratio_limited (h.start_level _) (h.solo_high k)
  · change Limited (0/_)
    rw [zero_div]; exact .zero

theorem step_pos (i) : 0 < p.step i :=
  mul_pos h.ok.R_pos ((Shadows.real _).pos (h.ok.good.extra_pos i))

theorem step_app (i) : Appreciable (p.step i) :=
  h.ok.R_app.mul ⟨_, .real _, (h.ok.good.extra_pos i).ne'⟩

theorem ratio (i) : p.step i / (p.solo i).q < K.real t := by
  rcases i with k|i
  · have q := scale_exact (h.solo_high k)
    have z : High 0 (p.step (.inl k) / (p.solo (.inl k)).q) := by
      dprice s.weight_pos [q, (h.step_app (.inl k)).price]
    exact z.shadows.lt (.real t) h.ok.good.pos
  · rw [div_lt_iff₀ (h.solo_pos _), p.solo_right, step, mul_comm p.c.R,
      ← lt_div_iff₀ h.ok.R_pos, mul_div_assoc]
    exact (Shadows.real _).lt ((Shadows.real t).mul (h.ok.sat_shadow i))
      (h.ok.good.extra_small _ i)

theorem loan (i) : (p.loan i).Good s t := by
  have v := h.solo_valid i
  have lt := lt_add_of_pos_right (p.solo i).q (h.step_pos i)
  have eq : (p.loan i).r - (p.loan i).q = p.step i := add_sub_cancel_left _ _
  refine ⟨h.ok.bounds, h.solo_pos i, lt, by rw [eq]; exact h.ratio i, h.solo_scale i,
    by rw [eq]; exact h.step_app i,
    v.spin, v.int, v.nonneg, h.solo_level i, (h.solo_pitch i).mono (by eprice [s.weight_pos]),
    Couple.above_eq h.ok.bounds _ (h.solo_pos i) lt⟩

theorem loan_x (i) : (p.loan i).x = (p.solo i).1 :=
  Prod.ext (Coord.pitch_mul (h.solo_pos i).ne') rfl

theorem knot : p.knot.Good s t := by
  refine ⟨h.ok.bounds, (h.ok.sat_plus j.a).pos, h.ok.internal_lt, h.ok.internal_ratio, ?_,
    h.ok.internal_app, .inr rfl, .zero, le_refl (0 : K), ?_, ?_, h.ok.internal_width⟩
  · have r := h.solo_scale (.inr j.a)
    rw [p.solo_right] at r
    exact r
  · change Limited (0/_); rw [zero_div]; exact .zero
  · change Price _ (p.c.sat j.a).pitch
    rw [h.ok.sat_pitch]
    exact (h.ok.price_target _).mono (by eprice [s.weight_pos])

theorem knot_chord : p.knot.chord = (p.solo j.A, p.solo j.B) := by
  rw [Jig.A, Jig.B, p.solo_right, p.solo_right]
  exact Prod.ext
    (Prod.ext (Prod.ext (Coord.pitch_mul (h.ok.sat_plus j.a).ne) rfl) rfl)
    (Prod.ext (Prod.ext (Coord.pitch_mul (h.ok.sat_plus j.b).ne) rfl) rfl)

theorem couple (x) (hx : j.leadActor x = true) :
    ∃ z : Couple, z.Good s t ∧ z.chord = (p.actor x, p.actor (j.mate x)) := by
  obtain ⟨i, rfl, n⟩ := (j.leadActor_eq x).mp hx
  rcases j.cases i with rfl|e|k
  · rw [j.mate_A]
    exact ⟨_, h.knot, h.knot_chord⟩
  · exact (n e).elim
  · rw [j.mate_free k]
    exact ⟨_, h.loan i, Prod.ext (Prod.ext (h.loan_x _) rfl) rfl⟩

theorem pos (x) : 0 < (p.point x).q := by
  rcases x with i|u
  · exact h.solo_pos _
  · exact (h.loan u.val).pos'

theorem pitch (x) : Price 0 (p.point x).pitch := by
  rcases x with i|u
  · exact h.solo_pitch _
  · change Price _ (p.loan u.val).x'.pitch
    rw [(h.loan u.val).pitch_x']
    exact price_carry (h.solo_pitch _) (h.loan u.val).shift.price

/-- Changing from carrier to private mate only adds small-scale momentum. -/
theorem extra (u) : Price 0 (p.point (.inr u) - p.point (.inl u.val)) := by
  have g := h.loan u.val
  let z := p.loan u.val
  change Price _ (z.x' - (p.solo u.val).1)
  rw [← h.loan_x]
  refine ⟨?_, g.step.price⟩
  have pitch : Price 0 z.z := by
    rw [← g.pitch_x']
    exact h.pitch (.inr u)
  change Price 0 (z.z * z.r - z.y * z.q)
  rw [show z.z * z.r - z.y * z.q = (z.z - z.y) * z.q + z.z * (z.r - z.q) by ring]
  exact g.unit.price.add (by simpa using pitch.mul g.step.price)

theorem charge (x) : ExactPrice (toll s (rank (j.name x))) (p.point x).q := by
  have k (i) : ExactPrice (toll s (rank i)) (p.solo i).q := by
    rcases i with k|i
    · exact scale_exact (h.solo_high k)
    · rw [p.solo_right]
      exact (h.ok.sat_app i).exactPrice
  rcases x with i|u
  · exact k i
  · have d := h.loan u.val
    have plus : Plus (toll s (rank u.val)) (p.solo u.val).q := ⟨k _, d.pos⟩
    refine (plus.of_le ?_ d.lt.le).toExactPrice
    exact price_carry plus.price (d.step.price.mono (by
      unfold toll
      split
      · eprice [s.weight_pos]
      · exact le_rfl))

theorem named_close (x) : Price 0 (p.point x - p.point (.inl (j.name x))) := by
  rcases x with i|u
  · rw [show j.name (.inl i) = i by rfl, sub_self]; exact .zero
  · exact h.extra u

theorem high_close {x k} (e : j.name x = .inl k) :
    Price 0 (p.point x - (highSign k : ℤ) • p.c.X k) := by
  refine (h.named_close x).sub_trans ?_
  rw [e, p.actor_high, ← smul_sub]
  exact price_zsmul _ (h.ok.leaf _)

theorem price (x) : Price (-s.bandN) (p.point x) := by
  have c := (h.charge x).price.mono
    (show -s.bandN ≤ toll s _ by unfold toll; split; exact le_rfl; eprice [s.weight_pos])
  refine ⟨?_, c⟩
  simpa [Coord.pitch_mul (h.pos x).ne'] using (h.pitch x).mul c

end Ready

namespace Stream

variable [Stencil] {t : ℝ} {A R : Type} [Reps A R] {f : A → Payload s j}
    (h : Stream t f) (g : ∀ a, (f a).Ready t)
omit [Stencil] in
theorem solo (i) (h : Stream t f) : Lifts (fun a => (f a).solo i) :=
  follow (pick_lifts _) (h.start.apply i)

include h g

theorem actor (x) : Lifts (fun a => (f a).actor x) := by
  rcases x with i|u
  · exact h.solo _
  let i := u.val
  have q : Lifts (fun a => ((f a).loan i).q) := (h.solo i).fst.snd
  have r : Lifts (fun a => ((f a).loan i).r) :=
    q.add (h.family.scale.mul (.const _))
  have y : Lifts (fun a => ((f a).loan i).y) :=
    (h.solo i).fst.fst.div q (fun a _ => ((g a).loan i).pos.ne')
  have z : Lifts (fun a => ((f a).loan i).z) :=
    y.add ((((LiftsOn.const _).mul (r.sub q)).div (q.mul r)
      (fun a _ => (mul_pos ((g a).loan i).pos ((g a).loan i).pos').ne')).sqrt)
  exact ((z.mul r).pair r).pair (h.solo i).snd

end Stream
end Payload

/-! ## Integer combinations inside a station

Use the following basis for combinations:

* the positively and negatively charged principal legs (as signed in
  the payload, not at the positive-charge representatives);
* the satellites;
* the differences, private mate minus carrier (both at their
  positive-charge representatives).

At large scale, charge cancellation is possible only when the
principal coefficients are constant; these can then be removed at
the expense of changing the satellite coefficients. At small scale,
the satellite charges and difference charges are independent.
-/

variable (p : Payload s j)

def momentum (m : j.Actor → ℤ) := ∑ x, m x • p.point x

def difference (i : Quire N) : Coord :=
  if h : j.Free i then p.point (.inr ⟨i, h⟩) - p.point (.inl i) else 0

def reserve (n : Fin N → ℤ) (z : Quire N → ℤ) : Coord :=
  ∑ i, n i • p.c.sat i + ∑ i, z i • difference p i

def extraCoef (m : j.Actor → ℤ) (i : Quire N) :=
  if h : j.Free i then m (.inr ⟨i, h⟩) else 0

def carrier (m : j.Actor → ℤ) (i : Quire N) :=
  (m (.inl i) + extraCoef m i) * (orientation i : ℤ)

variable (m : j.Actor → ℤ)

private theorem signed_point (i : Quire N) :
    carrier m i • p.c.legs i = (m (.inl i) + extraCoef m i) • p.point (.inl i) := by
  have e : p.point (.inl i) = (orientation i : ℤ) • p.c.legs i := pick_coord _ (p.start i)
  rw [e, carrier, mul_smul]

theorem momentum_eq :
    momentum p m = ∑ i, carrier m i • p.c.legs i + ∑ i, extraCoef m i • difference p i := by
  simp only [signed_point, add_smul, Finset.sum_add_distrib]
  rw [momentum, Fintype.sum_sum_type, add_assoc, add_right_inj, ← Finset.sum_add_distrib,
    ← Fintype.sum_subtype_add_sum_subtype j.Free]
  have no (x : {i // ¬ j.Free i}) : extraCoef m x = 0 := by
    rw [extraCoef, dite_eq_right x.property]
  simp only [no, zero_smul, add_zero, Finset.sum_const_zero]
  simp [extraCoef, difference, Subtype.property, ← mul_add]

/-- Coefficients of copies of the payload. -/
def lineWeight (j : Jig N) : j.Actor → ℤ
  | .inl i => orientation i
  | .inr _ => 0

omit [Zoom] [Request] [Design] [Forecast] in
theorem line_of {z : ℤ} (c : ∀ i, carrier m i = z) (e : ∀ i, extraCoef m i = 0) (x) :
    m x = z * lineWeight j x := by
  rcases x with i|⟨i, h⟩
  · rw [← c i, lineWeight, carrier, e]
    rcases Int.units_eq_one_or (orientation i) with u|u <;> simp [u]
  · simpa [lineWeight, extraCoef, h] using e i

def leadCoef (m : j.Actor → ℤ) : Quire 0 → ℤ :=
  Sum.elim (fun i => carrier m (.inl i)) Fin.elim0

theorem lead_bound (s : Stage) (k : ∀ x, (m x).natAbs ≤ s.storeCap) (i) :
    (leadCoef m i).natAbs ≤ gauge s := by
  have low (a) : (extraCoef m a).natAbs ≤ s.storeCap := by
    unfold extraCoef; split
    · exact k _
    · simp
  rcases i with i|i
  · simp only [leadCoef, Sum.elim_inl, carrier, Int.natAbs_mul, gauge]
    have b := k (.inl (.inl i))
    have := low (.inl i)
    rcases Int.units_eq_one_or (orientation (N := N) (.inl i)) with u|u <;>
      simp [u] <;> omega
  · exact Fin.elim0 i

private theorem lead_eq :
    momentum p m =
      ∑ i, carrier m (.inl i) • p.c.leaf i +
      reserve p (fun i => carrier m (.inr i)) (extraCoef m) := by
  rw [momentum_eq, Fintype.sum_sum_type, add_assoc]; rfl

omit [Request] [Design] [Forecast] in
private theorem q_shadow {x : Coord} {b : K} {r : ℝ} (h : Shadows (x.q / b) r) (m : ℤ) :
    Shadows ((m • x).q / b) (m * r) := by
  change Shadows ((m • x.q) / b) _
  rw [zsmul_eq_mul, mul_div_assoc]
  exact (Shadows.intCast _).mul h

omit [Request] [Design] [Forecast] in
private theorem sum_q {A : Type} [Fintype A] {x : A → Coord} {b : K} {r : A → ℝ}
    (h : ∀ i, Shadows ((x i).q / b) (r i)) :
    Shadows ((∑ i, x i).q / b) (∑ i, r i) := by
  rw [Coord.q, Prod.snd_sum, Finset.sum_div]
  exact .sum (fun i _ => h i)

namespace Payload.Ready

variable [Stencil] {p} {t : ℝ} (h : p.Ready t)
include h

private theorem difference_price (i) : Price 0 (difference p i) := by
  unfold difference; split
  · exact h.extra ⟨i, _⟩
  · exact .zero

private theorem reserve_price (n z) : Price 0 (reserve p n z) :=
  (Price.sum (fun _ _ => price_zsmul _ (h.ok.sat_price _))).add
    (Price.sum (fun _ _ => price_zsmul _ (h.difference_price _)))

private theorem large_or_flat (k : ∀ x, (m x).natAbs ≤ s.storeCap) :
    ExactPrice (-s.bandN) (momentum p m).q ∨
      ∃ z, ∀ i, carrier m (.inl i) = z := by
  obtain ⟨w, g, v⟩ := h.prime
  by_cases e : ∑ i, leadCoef m i * (w i).q = 0
  · obtain ⟨z, c⟩ := g.distinct (leadCoef m) (lead_bound m s k) e
    exact .inr ⟨z, fun i => c (.inl i)⟩
  left
  refine scale_exact ⟨_, ?_, e⟩
  have leg (i) : Shadows ((p.c.leaf i).q / s.n) (w (.inl i)).q :=
    shadow_near (x := (p.c.X i).q / s.n) (v.apply (.inl i)).fst.fst
      (scale_diff (h.ok.leaf i).snd s)
  rw [lead_eq, Fintype.sum_sum_type]
  simp only [Finset.sum_of_isEmpty, add_zero]
  refine shadow_near (sum_q (fun i => q_shadow (leg i) (carrier m (.inl i)))) (scale_diff ?_ s)
  rw [Coord.q, Coord.q, Prod.snd_add, add_sub_cancel_left]
  exact (h.reserve_price _ _).snd

private theorem flat_eq {z : ℤ} (k : ∀ i, carrier m (.inl i) = z) :
    momentum p m = reserve p (fun i => carrier m (.inr i) - z) (extraCoef m) := by
  have rel : ∑ i, p.c.leaf i = -∑ i, p.c.sat i := by
    have q := p.c.total_all.trans h.balance
    rw [Fintype.sum_sum_type] at q
    exact eq_neg_of_add_eq_zero_left q
  rw [lead_eq, reserve, reserve]
  simp only [k, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, rel, smul_neg]
  abel

private theorem difference_shadow (i) :
    Shadows (((extraCoef m i) • difference p i).q / p.c.R) (extraCoef m i * j.extra i) := by
  by_cases e : j.Free i
  · refine q_shadow ?_ _
    rw [difference, dite_eq_left e]
    change Shadows (((p.point _).q - (p.point (.inl i)).q) / p.c.R) _
    rw [p.extra_q ⟨i, e⟩, Payload.step, mul_div_cancel_left₀ _ h.ok.R_app.ne]
    exact .real _
  · rw [extraCoef, dite_eq_right e, zero_smul, Coord.q, Prod.snd_zero, zero_div, Int.cast_zero, zero_mul]
    exact .zero

private theorem reserve_or_flat (n) :
    ExactPrice 0 (reserve p n (extraCoef m)).q ∨
      ((∀ i, n i = 0) ∧ (∀ i, extraCoef m i = 0)) := by
  let f : Jig.Keys N → ℤ := Sum.elim n (extraCoef m)
  by_cases e : ∑ k, f k * j.price k = 0
  · have z := h.ok.good.independent f e
    exact .inr ⟨fun i => z (.inl i), fun i => z (.inr i)⟩
  left
  have a : Appreciable ((reserve p n (extraCoef m)).q / p.c.R) := by
    refine ⟨_, ?_, e⟩
    rw [Fintype.sum_sum_type, reserve, Coord.q, Prod.snd_add, add_div]
    exact (sum_q (fun i => q_shadow (h.ok.sat_shadow i) (n i))).add
      (sum_q (fun i => h.difference_shadow m i))
  simpa only [div_mul_cancel₀ _ h.ok.R_app.ne] using (a.mul h.ok.R_app).exactPrice

/-- A short combination on one station is either a multiple
of its payload, or still lives here in pitch, with detectable
charge on the large or small scale. -/
theorem combination (k : ∀ x, (m x).natAbs ≤ s.storeCap) :
    (∃ z, ∀ x, m x = z * lineWeight j x) ∨
    (Book.qBand s (momentum p m).q ∧ Price 0 (momentum p m).pitch) := by
  rcases h.large_or_flat m k with q|⟨z, f⟩
  · have b : Price (-s.bandN) (momentum p m).b :=
      (Price.sum (fun x _ => price_zsmul (m x) (h.price x))).fst
    right
    refine ⟨.inl q, ?_⟩
    rw [Coord.pitch]
    dprice s.weight_pos [q, b]
  rw [h.flat_eq m f]
  rcases h.reserve_or_flat m (fun i => carrier m (.inr i) - z) with q|⟨a, b⟩
  · right
    refine ⟨.inr q, ?_⟩
    have p := (h.reserve_price (fun i => carrier m (.inr i) - z) (extraCoef m)).fst
    rw [Coord.pitch]
    dprice s.weight_pos [q, p]
  · left
    refine ⟨z, line_of m ?_ b⟩
    rintro (i|i)
    · exact f i
    · exact sub_eq_zero.mp (a i)

end Payload.Ready

end

/-!
# On site

Move to a seat d on the belt. The pitch translation makes
no difference to pitch differences, or to the discrepancy
of a payload of zero total momentum. Here we bring along
some of the station results, and also start preparing for
reading back experiments near this placement.
-/

open ZoomCalc Plane Det

variable [Zoom]

def siteHom (d : K) : Coord →+ Coord where
  toFun x := x.site d
  map_zero' := Prod.ext (by simp [Coord.site, Coord.q, Coord.b]) rfl
  map_add' a b := Prod.ext (by
    simp only [Coord.site, Coord.q, Coord.b, Prod.fst_add, Prod.snd_add, mul_add]; abel) rfl

theorem return_home (d) (x : Coord) : (x.site (-d)).site d = x :=
  Prod.ext (by simp [Coord.site, Coord.q, Coord.b]) rfl

theorem global_pitch {x : Coord} (n : x.q ≠ 0) (d) :
    (x.site (-d)).pitch - d = x.pitch := by rw [Coord.site_pitch n]; abel

theorem local_lifts : Lifts (fun x : K × Reed => localReed x.1 x.2) := by
  unfold localReed Reed.B Reed.q
  zmove []

theorem keys_local {I : Type} [Fintype I] (p : Plane) (a : I → Reed)
    (n : ∀ i, (a i).q ≠ 0) (m : ∑ i, (a i).1 = 0) (y) :
    ∑ i, p.baseKey (localReed y (a i)) = ∑ i, p.baseKey (a i) := by
  have v : variance (fun i => (a i).1) Finset.univ = ∑ i, (Coord.cone (a i).1) := by
    rw [variance, m]; simp [Coord.cone, Coord.q]
  have e (i) : Coord.cone (localReed y (a i)).1 = Coord.ray (a i).1 y :=
    Coord.site_cone (n i) y
  rw [keys_eq p (fun i => localReed y (a i)), keys_eq p a, ← v, variance_center _ _ y, m]
  have z : Coord.ray 0 y = 0 := by simp [Coord.ray, Coord.b, Coord.q, Coord.cone]
  simp only [e, z, sub_zero]
  rfl

variable [Request] [Design] [Forecast] {s : Stage} {N : ℕ} {j : Jig N}

namespace Payload
variable (p : Payload s j)

def global (d) (x) := localReed (-d) (p.actor x)

def place (d : K) (x : j.Actor) : Coord := (p.global d x).1

theorem carrier (d) (i) :
    pick (orientation i) (p.global d (.inl i)) = localReed (-d) (p.start i) := by
  rw [global, pick_local, p.recover]

/-- Centered after small changes to momentum. -/
structure Hearing (d : K) (y : j.Actor → Coord) : Prop where
  near (x) : Price (tolerance s) ((y x).site d - p.point x)

variable [Stencil]

namespace Cleared
variable {p} {t : ℝ} (h : p.Cleared t)
include h

theorem place_pitch (d x) : Price 0 ((p.place d x).pitch - d) := by
  change Price 0 (((p.point x).site (-d)).pitch - d)
  rw [global_pitch (h.pos x).ne']
  exact h.pitch _

theorem right (d) :
    ∑ i, (orientation i : ℤ) • p.place d (.inl i) = 0 := by
  have e (i) : (orientation i : ℤ) • p.place d (.inl i) = siteHom (-d) (p.start i).1 := by
    rw [place, ← pick_coord, p.carrier]; rfl
  simp_rw [e]
  rw [← map_sum, show ∑ i, (p.start i).1 = 0 from h.start_balance, map_zero]

theorem twist (d) :
    IntK (∑ i, (orientation i : ℤ) • s.baseKey (p.global d (.inl i))) := by
  simp_rw [← pick_key, p.carrier]
  rw [keys_local _ _ (fun i => (h.ok.leg_low i).ne_zero) h.start_balance]
  exact h.keys

theorem ring (d) (m : j.Actor → ℤ) (k : ∀ x, (m x).natAbs ≤ s.storeCap) :
    let v := ∑ x, m x • p.place d x
    (∃ z, ∀ x, m x = z * lineWeight j x) ∨ (Book.qBand s v.q ∧ Price 0 (v.pitch - d)) := by
  dsimp only
  have e : (momentum p m).site (-d) = ∑ x, m x • p.place d x := by
    change siteHom (-d) _=_
    simp only [momentum, map_sum, map_zsmul]
    rfl
  rcases h.combination m k with a|⟨b, c⟩
  · exact .inl a
  right
  rw [← e, global_pitch (Shop.cost_band b).2.ne_zero]
  exact ⟨b, c⟩

theorem bond (d x) (hx : j.leadActor x = true) :
    let z : Bond := (p.global d x, p.global d (j.mate x))
    z.Valid s t (Couple.fee s) ∧
      s.κ + s.c * Coord.offset z.1.1 z.2.1 = mon (Couple.fee s) := by
  obtain ⟨u, k, e⟩ := h.couple x hx
  have r := k.valid.there (-d)
  have g : (u.chord.there (-d)).Gap s = mon (Couple.fee s) :=
    (k.valid.Gap _).trans k.gap
  rw [Gem.gap_eq_offset r] at g
  rw [e] at g r
  exact ⟨r, g⟩

end Cleared

open scoped ZoomCalc.Tablet in
theorem Stream.global {t : ℝ} {A R : Type} [Reps A R] {f : A → Payload s j}
    (h : Stream t f) (g : ∀ a, (f a).Ready t) {d : A → K} (l : Lifts d) :
    Lifts (fun y : A × j.Actor => (f y.1).global (d y.1) y.2) := by
  have actor : Lifts (fun y : A × j.Actor => (f y.1).actor y.2) :=
    switch (g := fun x y => (f y.1).actor x) (.snd .id) (fun x =>
      (follow (h.actor g x) (.fst .id) : _))
  exact (follow local_lifts (((follow l (.fst .id)).neg).pair actor) : _)

omit [Stencil] in
theorem hearing {d} (cost : Price (-s.belt) d) {y}
    (near : ∀ x, Price (room s) (y x - p.place d x)) :
    p.Hearing d y := by
  refine ⟨fun x => ?_⟩
  have e : (p.place d x).site d = p.point x := return_home ..
  rw [← e]
  refine ⟨?_, (near x).snd.mono (by eprice [s.weight_pos])⟩
  change Price _ (((y x).b - d * (y x).q) - ((p.place d x).b - d * (p.place d x).q))
  rw [sub_sub_sub_comm, ← mul_sub]
  exact ((near x).fst.mono (by eprice [s.weight_pos])).sub
    ((cost.mul (near x).snd).mono (by eprice [s.weight_pos]))

/-- Read-back score, still global. -/
def actual (p : Payload s j) (y : j.Actor → Coord) : Score N :=
  fun i => pick (orientation i) (y (.inl i), (p.actor (.inl i)).2)

def localScore (p : Payload s j) (d : K) (y : j.Actor → Coord) : Score N :=
  localReed d ∘ p.actual y

omit [Stencil] in
theorem actual_pair (y i) : (p.actual y i).2 = (p.start i).2 := by
  rw [← p.recover]
  simp only [actual, pick]
  split <;> rfl

omit [Stencil] in
theorem local_pair (d y i) : (p.localScore d y i).2 = (p.start i).2 :=
  p.actual_pair y i

variable {p} {t : ℝ} (h : p.Cleared t) {d : K} {y : j.Actor → Coord}
    (g : p.Hearing d y)

include g

omit [Stencil] in
theorem Hearing.centered (i) :
    Price (tolerance s) ((p.localScore d y i).1 - (p.start i).1) := by
  simp only [localScore, actual, Function.comp_apply]
  rw [← pick_local, ← p.recover, pick_coord, pick_coord, ← smul_sub]
  exact price_zsmul _ (g.near _)

namespace Cleared
include h

theorem performance : Performance t p.c (p.actual y) d where
  ok := h.ok
  safe := h.safe
  scale := h.scale
  close := g.centered
  valid i := by
    have v := h.start_valid i
    constructor
    · rw [Reed.spin, p.actual_pair]; exact v.spin
    · rw [Reed.level, p.actual_pair]; exact v.int
    · rw [Reed.level, p.actual_pair]; exact v.nonneg
  satellite i := by rw [Reed.spin, Reed.level, p.actual_pair]; exact ⟨rfl, rfl⟩
  level i := by rw [Reed.level, p.actual_pair]; exact h.start_level i

omit g in
private theorem momentum_bound (x) : (p.point x).Bounded s.bandN :=
  ⟨h.price x, (Shop.cost_band (Shop.toll_band (h.charge x))).2.mono (by eprice [s.weight_pos])⟩

theorem nearby_pitch (x) : Price 0 ((y x).pitch - d) := by
  have r := h.momentum_bound x
  have q := r.near (by eprice [s.weight_pos]) (g.near x)
  rw [← Coord.site_pitch (show (y x).q ≠ 0 from q.ne)]
  exact price_carry (h.pitch x) ((q.pitch_lip r (g.near x)).mono (by eprice [s.weight_pos]))

theorem seat (i) : Price 0 ((asLeg s (p.actual y i)).y - d) := by
  change Price 0 (Coord.pitch (p.actual y i).1 - d)
  rw [actual, pick_pitch]
  exact h.nearby_pitch g _

theorem terminal_valid (i) : (j.train.terminalScore (p.localScore d y) i).Valid := by
  rcases i with i|i
  · have v := (h.performance g).valid (.inl i)
    exact ⟨v.spin, v.int, v.nonneg⟩
  · exact Fin.elim0 i

end Cleared

namespace Hearing
omit [Stencil]

theorem merged (k I) :
    Price (tolerance s) (Train.mergeReeds (p.localScore d y) k I - Train.mergeReeds p.start k I) :=
  ⟨by
      change Price _ (∑ i ∈ I, (p.localScore d y i).1 - ∑ i ∈ I, (p.start i).1)
      rw [← Finset.sum_sub_distrib]
      exact Price.sum (fun i _ => g.centered i),
    by
      change Price _ ((p.localScore d y (.inl k)).2 - (p.start (.inl k)).2)
      rw [p.local_pair, sub_self]; exact .zero⟩

theorem socket (i) :
    Price (tiny s) (j.train.bond (p.localScore d y) i - p.socket i) := by
  refine Price.mono (p := tolerance s) ⟨g.merged _ _, g.merged _ _⟩ (by eprice [s.weight_pos])

theorem terminal :
    Price (s.ny 2) (j.train.terminalScore (p.localScore d y) - p.top) := by
  rw [← p.terminal]
  rintro (i|i)
  · exact (g.merged _ _).mono (by eprice [s.weight_pos])
  · exact Fin.elim0 i

end Hearing
end Payload

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Reserve
