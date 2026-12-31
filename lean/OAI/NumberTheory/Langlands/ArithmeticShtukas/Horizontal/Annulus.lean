module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Uniform in variance away from the origin. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal

open MeasureTheory ProbabilityTheory Set

theorem density_le (v : NNReal) {x : ℝ} (hx : x ≠ 0) :
    gaussianPDFReal 0 v x ≤ 1 / |x| := by
  apply (le_div_iff₀ (abs_pos.mpr hx)).mpr
  by_cases hv : v = 0
  · simp [hv]
  rw [← integral_gaussianPDFReal_eq_one 0 hv]
  have hi := integrable_gaussianPDFReal 0 v
  calc
    _ = ∫ _y in Icc 0 |x|, gaussianPDFReal 0 v x := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (abs_nonneg _), sub_zero, smul_eq_mul,
        mul_comm]
    _ ≤ ∫ y in Icc 0 |x|, gaussianPDFReal 0 v y := by
      apply setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) hi.integrableOn
        measurableSet_Icc
      intro y hy
      unfold gaussianPDFReal
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      apply div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
      rw [sub_zero, sub_zero]
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg hy.1] using hy.2)
    _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall
      (gaussianPDFReal_nonneg _ _))

theorem annulus (v : NNReal) {a d : ℝ} (ha : a ≠ 0) (hd : 0 ≤ d) :
    (gaussianReal 0 v).real (Icc (a - d) (a + d)) ≤ 4 * d / |a| := by
  have ha' := abs_pos.mpr ha
  rcases lt_or_ge d (|a| / 2) with h | h
  swap
  · apply measureReal_le_one.trans
    rw [le_div_iff₀ ha']
    linarith only [h, hd]
  have away {x : ℝ} (hx : x ∈ Icc (a - d) (a + d)) : |a| / 2 < |x| := by
    have h' : |a - x| ≤ d := abs_le.mpr (by constructor <;> linarith only [hx.1, hx.2])
    linarith only [h, h', abs_sub_abs_le_abs_sub a x]
  by_cases hv : v = 0
  · have no : (0 : ℝ) ∉ Icc (a - d) (a + d) := by
      intro h
      simpa using ((half_pos ha').trans (away h))
    rw [measureReal_def, hv, gaussianReal_zero_var, Measure.dirac_apply, indicator_of_notMem no,
      ENNReal.toReal_zero]
    positivity
  rw [measureReal_def, gaussianReal_apply_eq_integral _ hv, ENNReal.toReal_ofReal
    (integral_nonneg (gaussianPDFReal_nonneg _ _))]

  calc
    _ ≤ ∫ _x in Icc (a - d) (a + d), 1 / (|a| / 2) := by
      apply setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro x hx
      have hx' := away hx
      exact (density_le _ (abs_pos.mp ((half_pos ha').trans hx'))).trans
        (one_div_le_one_div_of_le (half_pos ha') hx'.le)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul,
        one_div_div]
      ring

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal
