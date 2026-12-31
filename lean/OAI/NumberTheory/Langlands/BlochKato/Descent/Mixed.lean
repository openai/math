module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.LinearCombination

/-!
# The mixed-difference bound

A two-variable version of the sweeps in sw:D1:continuity, sr:46:combine.
The weights may vary: the call here integrates them first. No quantiles needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Descent

open MeasureTheory Set Filter

/-- Difference taken in both arguments independently. -/
def mix {X Y : Type} (f : X → Y → ℝ) (x u : X) (y v : Y) : ℝ :=
  f x y - f u y - f x v + f u v

/-! ## One-dimensional sweep estimate -/

/-- Removing a discretization error controlled by a monotone function. -/
theorem le_sweep {G c : ℝ → ℝ}
    (step : ∀ s t, 0 ≤ s → s ≤ t → G t - G s ≤ (t - s) * (c s - c t))
    {s t} (hs : 0 ≤ s) (hst : s ≤ t) : G t ≤ G s := by
  have bound (n : ℕ) (s t) (hs : 0 ≤ s) (hst : s ≤ t) :
      (2:ℝ)^n * (G t - G s) ≤ (t-s) * (c s - c t) := by
    induction n generalizing s t with
    | zero => simpa using step s t hs hst
    | succ n ih =>
      rw [pow_succ]
      linear_combination
        2 * ih s ((s+t)/2) hs (by linarith) +
        2 * ih ((s+t)/2) t (by linarith) (by linarith)
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((t-s)*(c s-c t)/(G t-G s)) one_lt_two
  exact ((div_lt_iff₀ (by linarith : 0 < G t-G s)).1 hn).not_ge (bound n s t hs hst)

open intervalIntegral in
/-- Integration by parts for bounding finite differences. -/
theorem sweep_call {H c : ℝ → ℝ} (hc : Antitone c)
    (step : ∀ s t, 0 ≤ s → s ≤ t → H t - H s ≤ t * (c s - c t))
    {t} (ht : 0 ≤ t) :
    H t - H 0 + t * c t ≤ ∫ x in (0:ℝ)..t, c x := by
  let G t := H t + t * c t - ∫ x in (0:ℝ)..t, c x
  suffices G t ≤ G 0 by
    simp only [G, integral_same] at this
    linear_combination this
  refine le_sweep (c := c) ?_ le_rfl ht
  intro s u hs h
  have hi {a b} : IntervalIntegrable c volume a b := hc.intervalIntegrable
  have lo := integral_mono_on h (intervalIntegrable_const (c := c u)) hi (fun _ hx => hc hx.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at lo
  unfold G
  rw [← integral_add_adjacent_intervals (b := s) hi hi]
  linear_combination lo + step s u hs h

/-! ## Masses and costs on a window -/

/-- A monotone charge and a cofinal translation bound. -/
structure Charge (X : Type) [LE X] where
  h : X → ℝ
  h_mono : ∀ {x y}, x ≤ y → h x ≤ h y
  move : X → ℝ → X
  move_zero : ∀ x, move x 0 = x
  move_mono : ∀ x ⦃s t⦄, s ≤ t → move x s ≤ move x t
  cofinal : ∀ x u, ∃ t, u ≤ move x t

variable {X Y : Type} [Lattice X] [Lattice Y]

namespace Charge

variable (A : Charge X) (x u : X)

/-- From x towards x ⊔ u. -/
def path (t : ℝ) : X := A.move x t ⊓ (x ⊔ u)
def call (t : ℝ) : ℝ := A.h (x ⊔ u) - A.h (A.path x u t)
def cost : ℝ := ∫ t in Ioi (0:ℝ), A.call x u t
def energy : ℝ := A.cost x u + A.cost u x

lemma path_mono : Monotone (A.path x u) := fun _ _ h => inf_le_inf_right _ (A.move_mono x h)
lemma antitone : Antitone (A.call x u) := fun _ _ h =>
  sub_le_sub_left (A.h_mono (A.path_mono x u h)) _

@[simp] lemma path_zero : A.path x u 0 = x := by simp [path, move_zero]

lemma call_nonneg (t) : 0 ≤ A.call x u t := sub_nonneg.mpr (A.h_mono inf_le_right)

lemma cost_nonneg : 0 ≤ A.cost x u := integral_nonneg (A.call_nonneg x u)

lemma energy_nonneg : 0 ≤ A.energy x u := add_nonneg (A.cost_nonneg x u) (A.cost_nonneg u x)

lemma end_at_top : ∀ᶠ t in atTop,
    A.path x u t = x ⊔ u ∧ A.call x u t = 0 ∧ ∫ z in (0:ℝ)..t, A.call x u z = A.cost x u := by
  obtain ⟨s,hs⟩ := A.cofinal x (x ⊔ u)
  have p {t} (ht : s ≤ t) : A.path x u t = x ⊔ u :=
    inf_eq_right.mpr (hs.trans (A.move_mono x ht))
  have c {t} (ht : s ≤ t) : A.call x u t = 0 := by simp [call, p ht]
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop 0] with t ht ht₀
  refine ⟨p ht,c ht,?_⟩
  rw [intervalIntegral.integral_of_le ht₀]
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ?_
  rintro z ⟨hz,hz'⟩
  apply c
  by_contra! h
  exact hz' ⟨hz,h.le.trans ht⟩

end Charge

/-- The charges bound rectangular increments as one side grows within a path step. -/
structure Cross (A : Charge X) (B : Charge Y) (f : X → Y → ℝ) : Prop where
  mono {x u y v} (hx : x ≤ u) (hy : y ≤ v) : 0 ≤ mix f x u y v
  left (y t) {x u} (hx : x ≤ u) (ht : 0 ≤ t) :
    mix f x u y (B.move y t) ≤ t * (A.h u - A.h x)
  right (x t) {y v} (hy : y ≤ v) (ht : 0 ≤ t) :
    mix f x (A.move x t) y v ≤ t * (B.h v - B.h y)

namespace Cross

variable {A : Charge X} {B : Charge Y} {f : X → Y → ℝ} (h : Cross A B f)
variable (x u : X) (y v : Y)
include h

theorem upward {r : ℝ} (hr : 0 < r) :
    mix f x (x ⊔ u) y (y ⊔ v) ≤ r * A.cost x u + r⁻¹ * B.cost y v := by
  let H t := mix f x (A.path x u t) y (B.path y v (r*t))
  have al := (A.antitone x u).const_mul hr.le
  have ar : Antitone fun t => B.call y v (r*t) := fun _ _ ht =>
    B.antitone y v (mul_le_mul_of_nonneg_left ht hr.le)
  obtain ⟨T,hT,⟨px,cx,ix⟩,py,cy,iy⟩ :=
    ((eventually_ge_atTop 0).and ((A.end_at_top x u).and
      ((tendsto_id.const_mul_atTop hr).eventually (B.end_at_top y v)))).exists
  change B.path y v (r*T) = _ at py
  change B.call y v (r*T) = _ at cy
  change ∫ z in (0:ℝ)..r*T, B.call y v z = _ at iy
  have hh := sweep_call (H := H) (al.add ar) ?_ hT
  · rw [intervalIntegral.integral_add al.intervalIntegrable ar.intervalIntegrable,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left _ hr.ne', mul_zero, ix, iy, smul_eq_mul] at hh
    dsimp only [H] at hh
    rw [px,py,cx,cy,A.path_zero, mul_zero,B.path_zero] at hh
    unfold mix at hh ⊢
    linear_combination hh
  intro s t hs st
  have hx := A.path_mono x u st
  have hy := B.path_mono y v (mul_le_mul_of_nonneg_left st hr.le)
  have ht := hs.trans st
  have hl := h.left y (r*t) hx (mul_nonneg hr.le ht)
  have hr' := h.right x t hy ht
  have hl₀ := h.mono hx (show B.path y v (r*t) ≤ B.move y (r*t) from inf_le_left)
  have hr₀ := h.mono (hx.trans (show A.path x u t ≤ A.move x t from inf_le_left)) hy
  unfold mix at hl hr' hl₀ hr₀
  dsimp only [H,mix,Charge.call]
  linear_combination hl + hr' + hl₀ + hr₀

theorem upper {r : ℝ} (hr : 0 < r) :
    mix f x u y v ≤ r * A.energy x u + r⁻¹ * B.energy y v := by
  have a := h.upward x u y v hr
  have b := h.upward u x v y hr
  rw [sup_comm u x,sup_comm v y] at b
  have c := h.mono (le_sup_left (a := x) (b := u)) (le_sup_right (a := y) (b := v))
  have d := h.mono (le_sup_right (a := x) (b := u)) (le_sup_left (a := y) (b := v))
  unfold mix at *; unfold Charge.energy
  linear_combination a + b + c + d

theorem bound {r : ℝ} (hr : 0 < r) :
    |mix f x u y v| ≤ r * A.energy x u + r⁻¹ * B.energy y v :=
  abs_le'.mpr ⟨h.upper x u y v hr, by
    have a := h.upper u x y v hr
    unfold mix Charge.energy at *
    linear_combination a⟩

theorem bound_sq :
    mix f x u y v ^ 2 ≤ 4 * A.energy x u * B.energy y v := by
  have hd : discrim (A.energy x u) (-|mix f x u y v|) (B.energy y v) ≤ 0 := by
    apply discrim_le_zero
    intro r
    rcases le_or_gt r 0 with hr|hr
    · exact add_nonneg (add_nonneg (mul_nonneg (A.energy_nonneg ..) (mul_self_nonneg _))
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (abs_nonneg _)) hr)) (B.energy_nonneg ..)
    · linear_combination r * h.bound x u y v hr + B.energy y v * mul_inv_cancel₀ hr.ne'
  simpa [discrim, sub_nonpos] using hd

end Cross

end OAI.NumberTheory.Langlands.BlochKato.Descent
