module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Carrier circle averages

The angular variable in the laser geometric optics construction is treated
on its universal cover. Elementary average on this fixed-length circle here;
see also `CircleOp` for angular antiderivatives and parameter estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Function Set
open scoped Real

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Normalized average over `[0,2π]`, used for periodic profiles. -/
def circleMean (f : ℝ → E) : E :=
  (2 * π)⁻¹ • ∫ θ in 0..2 * π, f θ

variable {f g : ℝ → E}

theorem circleMean_congr (h : ∀ θ, f θ = g θ) : circleMean f = circleMean g :=
  congrArg circleMean (funext h)

@[simp]
theorem circleMean_zero : circleMean (fun _ => (0 : E)) = 0 := by
  rw [circleMean, intervalIntegral.integral_zero, smul_zero]

theorem circleMean_const [CompleteSpace E] (c : E) : circleMean (fun _ => c) = c := by
  rw [circleMean, intervalIntegral.integral_const, sub_zero, inv_smul_smul₀ Real.two_pi_pos.ne']

theorem circleMean_add (hf : Continuous f) (hg : Continuous g) :
    circleMean (fun θ => f θ + g θ) = circleMean f + circleMean g := by
  unfold circleMean
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    smul_add]

theorem circleMean_sub (hf : Continuous f) (hg : Continuous g) :
    circleMean (fun θ => f θ - g θ) = circleMean f - circleMean g := by
  unfold circleMean
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    smul_sub]

theorem circleMean_neg (f : ℝ → E) : circleMean (fun θ => -f θ) = -circleMean f := by
  unfold circleMean
  rw [intervalIntegral.integral_neg, smul_neg]

theorem circleMean_sum {ι : Type*} {s : Finset ι} {h : ι → ℝ → E}
    (hh : ∀ i ∈ s, Continuous (h i)) :
    circleMean (fun θ => ∑ i ∈ s, h i θ) = ∑ i ∈ s, circleMean (h i) := by
  unfold circleMean
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hh i hi).intervalIntegrable _ _),
    Finset.smul_sum]

theorem circleMean_smul (c : ℝ) (f : ℝ → E) :
    circleMean (fun θ => c • f θ) = c • circleMean f := by
  unfold circleMean
  rw [intervalIntegral.integral_smul, smul_comm]

theorem circleMean_smul_const [CompleteSpace E] (f : ℝ → ℝ) (c : E) :
    circleMean (fun θ => f θ • c) = circleMean f • c := by
  unfold circleMean
  rw [intervalIntegral.integral_smul_const, smul_assoc]

theorem circleMean_const_mul {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (f : ℝ → 𝕜) :
    circleMean (fun θ => c * f θ) = c * circleMean f := by
  unfold circleMean
  rw [intervalIntegral.integral_const_mul, mul_smul_comm]

theorem circleMean_mul_const {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → 𝕜) (c : 𝕜) :
    circleMean (fun θ => f θ * c) = circleMean f * c := by
  unfold circleMean
  rw [intervalIntegral.integral_mul_const, smul_mul_assoc]

theorem circleMean_clm [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) (hf : Continuous f) :
    circleMean (fun θ => L (f θ)) = L (circleMean f) := by
  unfold circleMean
  rw [L.intervalIntegral_comp_comm (hf.intervalIntegrable _ _), L.map_smul]

theorem circleMean_add_left (hf : Periodic f (2 * π)) (a : ℝ) :
    circleMean (fun θ => f (a + θ)) = circleMean f := by
  unfold circleMean
  rw [intervalIntegral.integral_comp_add_left, add_zero, hf.intervalIntegral_add_eq a 0, zero_add]

theorem circleMean_add_right (hf : Periodic f (2 * π)) (a : ℝ) :
    circleMean (fun θ => f (θ + a)) = circleMean f := by
  simpa only [add_comm a] using circleMean_add_left hf a

theorem circleMean_zero_of_hasDerivAt [CompleteSpace E]
    (hf : Periodic f (2 * π)) (hg : Continuous g) (h : ∀ θ, HasDerivAt f (g θ) θ) :
    circleMean g = 0 := by
  have hz : f (2 * π) = f 0 := by simpa only [zero_add] using hf 0
  rw [circleMean, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h θ)
    (hg.intervalIntegrable _ _), hz, sub_self, smul_zero]

theorem circleMean_deriv [CompleteSpace E]
    (hp : Periodic f (2 * π)) (hf : ContDiff ℝ 1 f) :
    circleMean (deriv f) = 0 :=
  circleMean_zero_of_hasDerivAt hp hf.continuous_deriv_one fun θ =>
    (hf.differentiable one_ne_zero θ).hasDerivAt

theorem norm_circleMean_le_of_forall_mem {C : ℝ}
    (h : ∀ θ ∈ Icc 0 (2 * π), ‖f θ‖ ≤ C) : ‖circleMean f‖ ≤ C := by
  rw [circleMean, norm_smul, Real.norm_of_nonneg (inv_pos.mpr Real.two_pi_pos).le,
    inv_mul_le_iff₀ Real.two_pi_pos, mul_comm _ C]
  simpa only [sub_zero, abs_of_pos Real.two_pi_pos] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := 0) (b := 2 * π)
      (C := C) (by
        rw [uIoc_of_le Real.two_pi_pos.le]
        exact fun θ hθ => h θ (Ioc_subset_Icc_self hθ))

theorem norm_circleMean_le {C : ℝ} (h : ∀ θ, ‖f θ‖ ≤ C) : ‖circleMean f‖ ≤ C :=
  norm_circleMean_le_of_forall_mem fun θ _ => h θ

theorem circleMean_nonneg {f : ℝ → ℝ} (h : ∀ θ, 0 ≤ f θ) :
    0 ≤ circleMean f :=
  mul_nonneg (inv_pos.mpr Real.two_pi_pos).le
    (intervalIntegral.integral_nonneg_of_forall Real.two_pi_pos.le h)

theorem circleMean_pos {f : ℝ → ℝ} (hp : Periodic f (2 * π))
    (hf : Continuous f) (h : ∀ θ, 0 ≤ f θ) (hpos : ∃ θ, 0 < f θ) :
    0 < circleMean f := by
  obtain ⟨a, ha⟩ := hpos
  rw [← circleMean_add_left hp a, circleMean, smul_eq_mul]
  refine mul_pos (inv_pos.mpr Real.two_pi_pos)
    (intervalIntegral.integral_pos Real.two_pi_pos ?_ (fun θ _ => h _) ?_)
  · exact (hf.comp (continuous_const.add continuous_id)).continuousOn
  · exact ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, by rwa [add_zero]⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser
