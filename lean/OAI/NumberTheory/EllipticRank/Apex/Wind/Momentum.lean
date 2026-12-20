module
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Radial
public import OAI.NumberTheory.RankCircuits.Momentum.Defs

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open MeasureTheory Set ProbabilityTheory OAI.NumberTheory.RankCircuits.Momentum
open scoped ENNReal

variable {ι : Type} [Fintype ι]

theorem lambda_blend {f : Mom ι → ℝ≥0∞} (hf : Measurable f) (h : f 0 = 0) :
    ∫⁻ p, f (mom ι p) ∂Λ (Space ι) =
      ∫⁻ p, ∫⁻ r in Ioi (0:ℝ), f ((rootTau/r) • mom ι p) ∂volume
          ∂stdGaussian (Space ι) := by
  rw [Λ, ← lintegral_indicator (measurableSet_singleton _).compl,
    show ({0}ᶜ : Set (Space ι)).indicator (fun p => f (mom ι p)) = _ from
      Set.indicator_eq_self.2 (by simpa [Function.support_subset_iff] using h),
    lintegral_map (by fun_prop) (by unfold scaleInv; fun_prop),
    lintegral_prod _ (by unfold scaleInv; fun_prop)]
  simp_rw [map_smul]; rfl

/-- At one Gaussian scale: Lebesgue change of variables. -/
theorem at_scale {f : Mom ι → ℝ≥0∞} (hf : Measurable f)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ p, f ((rootTau/r) • mom ι p) ∂stdGaussian (Space ι)
      = ∫⁻ p, radial (dim ι) (radius p) r * f p := by
  have h : 0 < rootTau := rootTau_pos
  let g (p : Mom ι) := ENNReal.ofReal (fog (dim ι) ((r/rootTau)*radius p)) * f p
  have mg : Measurable g := by unfold g; fun_prop
  rw [← lintegral_map (f := fun p => f ((rootTau/r) • p)) (by fun_prop) (by fun_prop),
    gaussian_mom, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  trans ∫⁻ p, g ((rootTau/r) • p)
  · refine lintegral_congr fun p => ?_
    dsimp only [g, Pi.mul_apply]
    rw [radius_smul, abs_of_pos (by positivity), ← mul_assoc, div_mul_div_cancel₀ h.ne',
      div_self hr.ne', one_mul]
  rw [← lintegral_map mg (by fun_prop), Measure.map_addHaar_smul _ (by positivity),
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ mg]
  have e : Module.finrank ℝ (Mom ι) = dim ι := by simp [Mom, dim]
  rw [e, abs_of_pos (by positivity), ← inv_pow, inv_div]
  simp only [g, radial, ENNReal.ofReal_mul (show 0 ≤ (r / rootTau) ^ dim ι by positivity),
    mul_assoc]

/-- Momentum density. -/
theorem lambda_density {f : Mom ι → ℝ≥0∞} (hf : Measurable f) (h : f 0 = 0) :
    ∫⁻ p, f (mom ι p) ∂Λ (Space ι) =
      ∫⁻ p, ENNReal.ofReal (dens ι (radius p)) * f p := by
  rw [lambda_blend hf h, lintegral_lintegral_swap (by fun_prop)]
  trans ∫⁻ r in Ioi (0:ℝ), ∫⁻ p, radial (dim ι) (radius p) r * f p
  · exact setLIntegral_congr_fun measurableSet_Ioi (fun r hr => at_scale hf hr)
  rw [lintegral_lintegral_swap (by unfold radial; fun_prop)]
  refine lintegral_congr fun p => ?_
  rw [lintegral_mul_const _ (by unfold radial; fun_prop)]
  by_cases hp : p = 0
  · simp [hp, h]
  rw [radial_eq _ (by simpa [radius, norm_pos_iff] using hp)]
  rfl

theorem lambda_set {s : Set (Mom ι)} (hs : MeasurableSet s) (h : 0 ∉ s) :
    Λ (Space ι) (mom ι ⁻¹' s) = ∫⁻ p in s, ENNReal.ofReal (dens ι (radius p)) := by
  have pre := hs.preimage (mom ι).continuous.measurable
  rw [← lintegral_indicator_one pre, ← lintegral_indicator hs]
  change ∫⁻ p, s.indicator (fun _ => 1) (mom ι p) ∂Λ (Space ι) = _
  rw [lambda_density (by fun_prop) (by simp [h])]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ s <;> simp [hp]

end OAI.NumberTheory.EllipticRank.Wind
