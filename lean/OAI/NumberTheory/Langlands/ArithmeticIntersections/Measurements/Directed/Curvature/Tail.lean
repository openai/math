module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Gaussian tail comparison -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open Filter Real
open scoped Topology
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Lower bound for a Gaussian on an interval to the right of zero. -/
public lemma gaussian_interval {v : ℝ≥0} (hv : v ≠ 0) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    (y - x) * gaussianPDFReal 0 v y ≤ (gaussianReal 0 v).real (Set.Ioc x y) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ hv]
  rw [ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  calc
    _ = ∫ _ : ℝ in Set.Ioc x y, gaussianPDFReal 0 v y := by
      simp [hy]
    _ ≤ _ := by
      apply setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
        (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioc
      rintro z ⟨hz, hz'⟩
      have : 0 ≤ z := hx.trans hz.le
      simp only [gaussianPDFReal, sub_zero]
      gcongr

/-- If a centered Gaussian often has a given exponential upper-tail bound, its variance
is bounded by the corresponding quadratic rate. -/
public lemma tail_compare {v : ℝ≥0} {b c d : ℝ}
    (h : ∃ᶠ a in (atTop : Filter ℝ), 0 ≤ b * a + c ∧
      (gaussianReal 0 v).real (Set.Ioi (b * a + c)) ≤ exp (-(a ^ 2 * d / 2))) :
    v * d ≤ b ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp; positivity
  have hv' : 0 < (v : ℝ) := by positivity
  let K : ℝ := (√(2 * π * v))⁻¹
  have hk : 0 < K := by unfold K; positivity
  have hdiv (x : ℝ) : Tendsto (fun a => x / a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  suffices -b ^ 2 / (2 * v) ≤ -(d / 2) by
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have ht : Tendsto (fun a => log K / a / a + (-(b + (c + 1) / a) ^ 2) / (2 * v)) atTop
      (𝓝 (-b ^ 2 / (2 * v))) := by
    simpa using ((hdiv (log K)).div_atTop tendsto_id).add
      (((((hdiv (c + 1)).const_add b).pow 2).neg).div_const (2 * (v : ℝ)))
  apply le_of_tendsto_of_tendsto_of_frequently ht tendsto_const_nhds
  refine (h.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro a ⟨⟨hx, htail⟩, ha⟩
  have h' := gaussian_interval hv hx (le_add_of_nonneg_right (show 0 ≤ (1 : ℝ) by norm_num))
  rw [add_sub_cancel_left, one_mul, gaussianPDFReal, sub_zero] at h'
  have hl : log K + -(b * a + c + 1) ^ 2 / (2 * v) ≤ -(a ^ 2 * d / 2) := by
    apply exp_le_exp.mp
    rw [exp_add, exp_log hk]
    exact h'.trans ((measureReal_mono Set.Ioc_subset_Ioi_self).trans htail)
  calc
    _ = (log K + -(b * a + c + 1) ^ 2 / (2 * v)) / a ^ 2 := by field_simp; ring
    _ ≤ -(a ^ 2 * d / 2) / a ^ 2 := by gcongr
    _ = _ := by field_simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
