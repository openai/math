module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecoveryDefinition
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Spatial weights for the interior estimates

The heat and Stokes estimates use positivity, a minimum scale, a cap, the
triangle inequality and one integral test. Stating those properties separately
allows the weight to depend on distance to a family of separated centers.
-/

open OAI.Analysis Calculus.JetBounds VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery

open _root_.MeasureTheory Set Filter
open scoped FastVector Topology

/-!
## A radial integral test

Both singular integral estimates below are dominated by a sum of two radial
kernels with a fixed total integral. Use the test in physical coordinates.
-/

/-- Singular test density at scale `s`. -/
def density (s : ℝ) (x : R3) : ℝ :=
  s / (‖x‖ ^ 2 * (s + ‖x‖) ^ 2)

variable {s : ℝ}

lemma density_nonneg (hs : 0 ≤ s) (x : R3) : 0 ≤ density s x := by
  unfold density
  positivity

def mass : ℝ := 3 * volume.real (Metric.ball (0 : R3) 1)

lemma mass_pos : 0 < mass :=
  mul_pos (by norm_num) (ENNReal.toReal_pos (Metric.measure_ball_pos _ _ zero_lt_one).ne'
    measure_ball_lt_top.ne)

lemma radial (hs : 0 < s) :
    (∫ x in Ioi (0 : ℝ), x ^ 2 * (s / (x ^ 2 * (s + x) ^ 2))) = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (g := fun x => -s / (s + x)) (l := 0)]
  · rw [add_zero, neg_div, div_self hs.ne', zero_sub, neg_neg]
  · exact (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (by simpa using hs.ne')).continuousWithinAt
  · intro x (hx : 0 < x)
    convert! (hasDerivAt_const x (-s)).div ((hasDerivAt_id' x).const_add s)
      (add_pos hs hx).ne' using 1
    field_simp
    ring
  · intro x (hx : 0 < x)
    positivity
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ s tendsto_id)

lemma integral_density (hs : 0 < s) : ∫ x, density s x = mass := by
  have dim : Module.finrank ℝ R3 = 3 := by
    exact (finrank_euclideanSpace (ι := Fin 3)).trans (Fintype.card_fin _)
  unfold density
  rw [integral_fun_norm_addHaar _ (fun x => s / (x ^ 2 * (s + x) ^ 2))]
  simp only [dim, Nat.reduceSub, smul_eq_mul, radial hs, mul_one, nsmul_eq_mul,
    Nat.cast_ofNat]
  rfl

lemma integrable_density (hs : 0 < s) : Integrable (density s) := by
  by_contra hi
  exact mass_pos.ne' ((integral_density hs).symm.trans (integral_undef hi))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- To bound an integral, dominate by the density centered at either point.
No split of the integral itself is needed. -/
lemma test {B : ℝ} {f : R3 → E} (hs : 0 < s) (hB : 0 ≤ B) (z : R3)
    (h : ∀ y : R3, 0 < ‖y‖ → 0 < ‖z - y‖ →
      ‖f y‖ ≤ B * density s y ∨ ‖f y‖ ≤ B * density s (z - y)) :
    ‖∫ y, f y‖ ≤ B * (2 * mass) := by
  have h0 (a : R3) : ∀ᵐ y : R3 ∂volume, y ≠ a := by
    simp [ae_iff]
  have h1 := integrable_density hs
  have h2 := h1.comp_sub_left z
  calc
    _ ≤ ∫ y, B * (density s y + density s (z - y)) := by
      apply norm_integral_le_of_norm_le ((h1.add h2).const_mul _)
      filter_upwards [h0 0, h0 z] with y hy hy'
      rcases h y (norm_pos_iff.mpr hy) (norm_pos_iff.mpr (sub_ne_zero.mpr hy'.symm)) with hy | hy
      · exact hy.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (density_nonneg hs.le _)) hB)
      · exact hy.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
          (density_nonneg hs.le _)) hB)
    _ = _ := by
      rw [integral_const_mul, integral_add h1 h2, integral_sub_left_eq_self,
        integral_density hs, two_mul]

/-- The tail test works for inverse-square weights. `S` may be smaller
than the radius at the observation point. -/
lemma test_tail (r : Radius) (x : R3) {S B : ℝ} {f : R3 → E}
    (hS : 0 < S) (hx : S ≤ r x) (hB : 0 ≤ B)
    (h : ∀ z : R3, ‖f z‖ ≤
      B * (S / (S + ‖z‖) ^ 4) * (1 + (r x / r (x - z)) ^ 2)) :
    ‖∫ z, f z‖ ≤ 1024 * B * (2 * mass) := by
  apply test hS (by positivity) (x - r.center)
  intro z hz hz'
  rcases le_or_gt (r x) (2 * r (x - z)) with hsmall | hsmall
  · left
    unfold density
    pay [h z, hsmall, hz, hx, hS, hB]
  right
  have hdist : ‖x - r.center - z‖ ≤ r (x - z) := by
    have hl : r (x - z) < r.cap :=
      ((le_mul_of_one_le_left (r.pos _).le one_le_two).trans_lt hsmall).trans_le (r.le_cap x)
    rw [r.eq, min_lt_iff] at hl
    have hm := hl.resolve_left (lt_irrefl _)
    rw [sub_right_comm, r.eq, min_eq_right hm.le]
    exact le_add_of_nonneg_left r.base_pos.le
  have htri := r.triangle x (x - z)
  rw [sub_sub_cancel] at htri
  unfold density
  pay [h z, hdist, htri, hsmall, hz', hz, hx, hS, hB]

/-- The inverse-square integral test needed for distant stresses. -/
def TailBound (r : R3 → ℝ) : Prop :=
  ∀ (x : R3) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S B : ℝ} {f : R3 → E}, 0 < S → S ≤ r x → 0 ≤ B →
    (∀ z, ‖f z‖ ≤ B * (S / (S + ‖z‖) ^ 4) * (1 + (r x / r (x - z)) ^ 2)) →
    ‖∫ z, f z‖ ≤ 2 ^ 40 * B * mass

/-- A spatial scale for interior parabolic estimates. -/
structure SpatialWeight where
  toFun : R3 → ℝ
  center : R3
  cap : ℝ
  pos (x : R3) : 0 < toFun x
  center_le (x : R3) : toFun center ≤ toFun x
  le_cap (x : R3) : toFun x ≤ cap
  triangle (x y : R3) : toFun x ≤ toFun y + ‖x - y‖
  tail : TailBound toFun

instance : CoeFun SpatialWeight (fun _ => R3 → ℝ) := ⟨SpatialWeight.toFun⟩

def Radius.toWeight (r : Radius) : SpatialWeight where
  toFun := r
  center := r.center
  cap := r.cap
  pos := r.pos
  center_le := r.center_le
  le_cap := r.le_cap
  triangle := r.triangle
  tail x _ _ _ _ _ _ hS hx hB h :=
    (test_tail r x hS hx hB h).trans (by pay [hB, mass_pos])

instance : Coe Radius SpatialWeight := ⟨Radius.toWeight⟩

/-- Weighted conclusions: the velocity has degree -1, and we pay two extra
inverse lengths for the time differences. -/
structure WeightedEnvelope (k : ℕ) (r : SpatialWeight) (C : ℝ) (v : ℝ → R3 → R3) (I : Set ℝ) :
    Prop where
  jet : ∀ t ∈ I, ∀ x, JetBoundAt k 1 (r x) (v t) x (C / r x)
  time {s t} : s ∈ I → t ∈ I → ∀ x,
    JetBoundAt (k - 2) 1 (r x) (v t - v s) x (C * |t - s| / r x ^ 3)

/-- A priori estimates through the initial time with polynomial losses.
For `v`, the only quantitative hypothesis along the open interval is on speed.
The drift `w` can be zero. -/
def WeightedInterior (k N : ℕ) : Prop :=
  ∀ (r : SpatialWeight) {B ν a b : ℝ} {v w : ℝ → R3 → R3},
    10 ≤ B → ν ∈ Icc (1 / B) B → DriftSlab ν v w a b →
    (∃ C : ℝ, ∀ t ∈ Icc a b, JetBoundOn k 1 1 (v t) univ C) →
    (∀ t ∈ Icc a b, ∀ x, JetBoundAt k 1 (r x) (w t) x (1 / r x)) →
    (∀ x, JetBoundAt k 1 (r x / B) (v a) x (B / r x)) →
    (∀ t ∈ Icc a b, ∀ x, ‖v t x‖ ≤ B / r x) →
    WeightedEnvelope k r (B ^ N) v (Icc a b)

end OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery
