module

public import OAI.NumberTheory.Langlands.Arch.Rect.RectBounds
import OAI.Topology.Langlands.SubgroupSecondCountable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rectangular kernel: measurability and linearity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open _root_.MeasureTheory MGL
open scoped SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  [MeasurableSpace K] [BorelSpace K] {m : ℕ}
    (ψ : AddCharacter K) (Φ : 𝓢(Mat m K, ℂ)) {W : MGL m K → ℂ} (χ : LocalChar K)

omit [MeasurableSpace K] [BorelSpace K] in
lemma continuous_aFn :
    Continuous fun p : MGL m K × MGL (m+1) K × unip (m+1) K =>
      aFn ψ Φ p.1 p.2.1 p.2.2 := by
  unfold aFn
  fun_prop

lemma measurable_A : Measurable (Function.uncurry (A ψ Φ)) := by
  apply StronglyMeasurable.measurable
  unfold A Function.uncurry
  apply StronglyMeasurable.integral_prod_right
  have hc : Continuous fun p : (MGL m K × MGL (m+1) K) × unip (m+1) K =>
      (p.1.1, p.1.2, p.2) := by fun_prop
  exact ((continuous_aFn ψ Φ).comp hc).stronglyMeasurable

lemma measurable_dFn (hW : Measurable W) :
    Measurable (Function.uncurry (dFn ψ Φ W χ)) := by
  unfold Function.uncurry dFn
  apply Measurable.mul
  · fun_prop
  apply Measurable.mul
  · fun_prop
  · have := (measurable_A ψ Φ).comp measurable_swap
    exact this

lemma measurable_D (hW : Measurable W) : Measurable (D ψ Φ W χ) := by
  apply StronglyMeasurable.measurable
  unfold D
  apply StronglyMeasurable.integral_prod_right
  exact (measurable_dFn ψ Φ χ hW).stronglyMeasurable

lemma measurable_dAbs (hW : Measurable W) : Measurable (dAbs ψ Φ W χ) := by
  apply StronglyMeasurable.measurable
  unfold dAbs
  apply StronglyMeasurable.integral_prod_right
  exact (measurable_dFn ψ Φ χ hW).norm.stronglyMeasurable

variable {ψ} (W)

lemma decay_D_of_dAbs {b : ℝ} (hd : Decay b (dAbs ψ Φ W χ)) : Decay b (D ψ Φ W χ) := by
  intro c hc J
  obtain ⟨C, hC, h⟩ := hd c hc J
  refine ⟨C, hC, fun u a k => le_trans ?_ (h u a k)⟩
  exact mul_le_mul_of_nonneg_right ((norm_D_le ..).trans (le_abs_self _))
    (pow_nonneg (ratios_pos _).le _)

variable (ψ)

lemma A_smul (c : ℂ) (h g) : A ψ (c • Φ) h g = c * A ψ Φ h g := by
  unfold A
  rw [← integral_const_mul]
  simp [aFn, mul_assoc]

lemma D_smul (c : ℂ) : D ψ (c • Φ) W χ = c • D ψ Φ W χ := by
  ext g
  rw [Pi.smul_apply, smul_eq_mul]
  unfold D
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun h => ?_)
  simp only [dFn, A_smul]
  ring

namespace Estimates

variable {ψ Φ W}

lemma A_add (he : Estimates m ψ) (Φ Φ' : 𝓢(Mat m K, ℂ)) (h g) :
    A ψ (Φ + Φ') h g = A ψ Φ h g + A ψ Φ' h g := by
  unfold A
  rw [← integral_add (he.integrable_aFn Φ h g) (he.integrable_aFn Φ' h g)]
  simp [aFn, add_mul]

lemma D_add (he : Estimates m ψ) {b : ℝ} (hW : Input m ψ b W) (Φ Φ') :
    D ψ (Φ + Φ') W χ = D ψ Φ W χ + D ψ Φ' W χ := by
  funext g
  rw [Pi.add_apply]
  unfold D
  rw [← integral_add (he.integrable_dFn hW Φ χ g) (he.integrable_dFn hW Φ' χ g)]
  simp only [dFn, he.A_add, mul_add]

/-- D as a linear map of the test function. -/
def lift (he : Estimates m ψ) {b : ℝ} (hW : Input m ψ b W) :
    𝓢(Mat m K, ℂ) →ₗ[ℂ] (MGL (m+1) K → ℂ) where
  toFun Φ := D ψ Φ W χ
  map_add' := he.D_add χ hW
  map_smul' c Φ := D_smul ψ Φ W χ c

end Estimates
end OAI.NumberTheory.Langlands.Arch.Rect
