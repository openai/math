module
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Chart
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

/- The explicit standard Gaussian density calculation is analogous
to OAI.NumberTheory.HeckeWeil.Window.Density (there in dimension two). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {ι : Type} [Fintype ι]

/-- Standard Gaussian density as function of radius. -/
def fog (n : ℕ) (r : ℝ) := (rootTau⁻¹)^n * Real.exp (-(r^2/2))

@[fun_prop] theorem continuous_fog (n) : Continuous (fog n) := by unfold fog; fun_prop

theorem fog_pos (n r) : 0 < fog n r := by have := rootTau_pos; unfold fog; positivity

theorem gaussian_mom :
    Measure.map (mom ι) (stdGaussian (Space ι)) =
      volume.withDensity (fun p => ENNReal.ofReal (fog (dim ι) (radius p))) := by
  have fac (p : Mom ι) : fog (dim ι) (radius p) = ∏ k, gaussianPDFReal 0 1 (p k) := by
    simp [fog, dim, rootTau, gaussianPDFReal, Finset.prod_mul_distrib,
      ← Real.exp_sum, radius_sq, ← Finset.sum_div]
    left; ring
  have step : Measure.map (mom ι) (stdGaussian (Space ι)) =
      Measure.pi (fun _ => gaussianReal 0 1) := by
    let i : Space ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Option ι) :=
      ⟨(mom ι).toLinearEquiv.trans (WithLp.linearEquiv ..).symm, radius_mom⟩
    have : (mom ι : Space ι → Mom ι) = WithLp.ofLp ∘ i := rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map,
        ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  rw [step]
  apply Measure.pi_eq
  intro s hs
  have integrable k : Integrable (gaussianPDFReal 0 1) (volume.restrict (s k)) :=
    (integrable_gaussianPDFReal ..).restrict
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [fac]
  rw [volume_pi, Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (.fintype_prod integrable)
      (.of_forall fun _ => Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg ..),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun _ _ => integral_nonneg (fun _ => gaussianPDFReal_nonneg ..))]
  apply Finset.prod_congr rfl
  intro i _
  rw [gaussianReal_apply _ one_ne_zero]
  exact ofReal_integral_eq_lintegral_ofReal (integrable i)
    (.of_forall fun _ => gaussianPDFReal_nonneg ..)

end OAI.NumberTheory.EllipticRank.Wind
