module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Analyticity of dominated integrals, in particular Mellin integrals
-/

namespace OAI.Analysis.Langlands
open MeasureTheory Filter Metric
open scoped Topology
set_option autoImplicit false

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] {μ : Measure α}

variable {z : ℂ} {F : ℂ → α → E} {U : Set ℂ} {g : α → ℝ}

public theorem hasDerivAt_integral_complex
    (hU : U ∈ 𝓝 z)
    (hmeas : ∀ w ∈ U, AEStronglyMeasurable (F w) μ)
    (hdiff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun w ↦ F w x) U)
    (hg : Integrable g μ)
    (hb : ∀ᵐ x ∂μ, ∀ w ∈ U, ‖F w x‖ ≤ g x) :
    Integrable (fun x ↦ deriv (fun w ↦ F w x) z) μ ∧
      HasDerivAt (fun w ↦ ∫ x, F w x ∂μ)
        (∫ x, deriv (fun w ↦ F w x) z ∂μ) z := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hU
  have hs : ball z (r/2) ⊆ U := (ball_subset_ball (half_le_self hr.le)).trans h
  have hz := mem_of_mem_nhds hU
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z (half_pos hr)) (eventually_of_mem hU hmeas) _ _ _ (hg.div_const (r/2))
  · filter_upwards [hdiff] with x hx w hw
    exact (hx.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds hw) hs)).hasDerivAt
  · exact hg.mono' (hmeas z hz) (hb.mono fun _ hx => hx _ hz)
  · have : ∀ᶠ w in 𝓝[≠] z, w ∈ U := nhdsWithin_le_nhds hU
    obtain ⟨w, hw, hmem⟩ := exists_seq_forall_of_frequently this.frequently
    apply aestronglyMeasurable_of_tendsto_ae
      (f := fun i x ↦ slope (fun t ↦ F t x) z (w i)) atTop
    · exact fun i => ((hmeas _ (hmem i)).sub (hmeas z hz)).const_smul _
    · filter_upwards [hdiff] with x hx
      exact (hx.differentiableAt hU).hasDerivAt.tendsto_slope.comp hw
  · filter_upwards [hdiff,hb] with x hx hb w hw
    have c : closedBall w (r/2) ⊆ U := by
      intro v hv
      rw [mem_ball] at hw
      rw [mem_closedBall] at hv
      exact h (mem_ball.mpr (by linarith [dist_triangle v w z]))
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      (hx.diffContOnCl_ball c) (fun v hv => hb _ (c (sphere_subset_closedBall hv)))

variable [CompleteSpace E]

public theorem analyticAt_integral_complex
    (hU : U ∈ 𝓝 z)
    (hmeas : ∀ w ∈ U, AEStronglyMeasurable (F w) μ)
    (hdiff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun w ↦ F w x) U)
    (hg : Integrable g μ)
    (hb : ∀ᵐ x ∂μ, ∀ w ∈ U, ‖F w x‖ ≤ g x) :
    AnalyticAt ℂ (fun w ↦ ∫ x, F w x ∂μ) z :=
  DifferentiableOn.analyticAt (fun _ hw =>
    (hasDerivAt_integral_complex (mem_interior_iff_mem_nhds.mp hw) hmeas hdiff hg hb).2
      |>.differentiableAt.differentiableWithinAt) (interior_mem_nhds.mpr hU)

/-- Analyticity in the interior of absolute convergence. -/
public theorem analyticAt_expIntegral (v : α → ℝ)
    (hF : ∀ w x, F w x = Complex.exp (v x * w) • F 0 x)
    (hi : ∀ᶠ w in 𝓝 z, Integrable (F w) μ) :
    AnalyticAt ℂ (fun w ↦ ∫ x, F w x ∂μ) z := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hi
  have h' := half_pos hr
  let a := z + ((r/2 : ℝ) : ℂ)
  let b := z - ((r/2 : ℝ) : ℂ)
  have ha : Integrable (F a) μ := h (by
    simp only [a, mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h']; exact half_lt_self hr)
  have hb : Integrable (F b) μ := h (by
    simp only [b, mem_ball, dist_eq_norm, sub_right_comm z, sub_self, zero_sub, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h']; exact half_lt_self hr)
  refine analyticAt_integral_complex (ball_mem_nhds z h') ?_ ?_ (ha.norm.add hb.norm) ?_
  · intro w hw
    have i : Integrable (F w) μ := h (ball_subset_ball (half_le_self hr.le) hw)
    exact i.aestronglyMeasurable
  · exact Eventually.of_forall fun x => by
      rw [funext fun w => hF w x]
      exact Differentiable.differentiableOn (by fun_prop)
  apply Eventually.of_forall
  intro x w hw
  have : |w.re - z.re| < r/2 := by
    simpa using (Complex.abs_re_le_norm (w - z)).trans_lt (show ‖w-z‖ < r/2 by
      simpa [dist_eq_norm] using hw)
  have norm (t : ℂ) : ‖F t x‖ = Real.exp (v x * t.re) * ‖F 0 x‖ := by
    rw [hF]; simp [norm_smul, Complex.norm_exp]
  change ‖F w x‖ ≤ ‖F a x‖ + ‖F b x‖
  rcases le_total 0 (v x) with hv|hv
  · apply le_add_of_le_of_nonneg _ (norm_nonneg _)
    rw [norm, norm a]
    have : w.re ≤ a.re := by simpa only [a, Complex.add_re, Complex.ofReal_re]
      using (show w.re ≤ z.re + r/2 by linarith [(abs_lt.mp this).2])
    gcongr
  · apply le_add_of_nonneg_of_le (norm_nonneg _)
    rw [norm, norm b]
    have : b.re ≤ w.re := by simpa only [b, Complex.sub_re, Complex.ofReal_re]
      using (show z.re - r/2 ≤ w.re by linarith [(abs_lt.mp this).1])
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left this hv)) (norm_nonneg _)

public theorem analyticAt_mellinIntegral (v : α → ℝ) (hv : ∀ x, 0 < v x)
    (hF : ∀ w x, F w x = ((v x : ℂ) ^ w) • F 0 x)
    (hi : ∀ᶠ w in 𝓝 z, Integrable (F w) μ) :
    AnalyticAt ℂ (fun w ↦ ∫ x, F w x ∂μ) z := by
  refine analyticAt_expIntegral (fun x ↦ Real.log (v x)) (fun w x ↦ ?_) hi
  rw [hF, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hv x).ne'),
    Complex.ofReal_log (hv x).le]

end OAI.Analysis.Langlands
