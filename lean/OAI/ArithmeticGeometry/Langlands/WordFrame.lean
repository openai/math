module

public import OAI.NumberTheory.Langlands.LocalFieldIntegers
public import OAI.LinearAlgebra.Langlands.Vector
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Frames of bounded precision cost

For prefix arguments on words over the integers of a nonarchimedean local field,
we prescribe bases of row or column vectors. They need not be bases integrally:
only both basis and dual basis must have controlled norms.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

variable {ι : Type} [Fintype ι]

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

theorem resChar_real_gt (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    1 < ((resChar K).val : ℝ) := by exact_mod_cast (resChar K).property.one_lt

open scoped Classical

/-- An integral family with dual vectors in `p⁻ᵏ` times the standard lattice. -/
structure ApproxBasis (f : ι → ι → K) (k : ℕ) : Prop where
  norm_le : ∀ i, ‖f i‖ ≤ 1
  dual : ∀ i, ∃ v : ι → K, ‖v‖ ≤ ((resChar K).val : ℝ)^k ∧
    ∀ j, f j ⬝ᵥ v = if j = i then 1 else 0

namespace ApproxBasis

lemma mono {f : ι → ι → K} {k k' : ℕ} (h : ApproxBasis f k) (hk : k ≤ k') :
    ApproxBasis f k' := by
  refine ⟨h.norm_le, fun i ↦ ?_⟩
  obtain ⟨v, h₁, h₂⟩ := h.dual i
  exact ⟨v, h₁.trans (pow_le_pow_right₀ (resChar_real_gt K).le hk), h₂⟩

lemma of_linearIndependent {f : ι → ι → K}
    (hn : ∀ i, ‖f i‖ ≤ 1) (hf : LinearIndependent K f) :
    ∃ k : ℕ, ApproxBasis f k := by
  obtain ⟨U, hU⟩ := Matrix.linearIndependent_rows_iff_isUnit.mp
    (show LinearIndependent K (Matrix.of f).row from hf)
  let g : ι → ι → K := fun i j => (U⁻¹ : (Matrix ι ι K)ˣ).val j i
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖g‖ (resChar_real_gt K)
  refine ⟨k, hn, fun i ↦ ⟨g i, (norm_le_pi_norm g i).trans hk.le, fun j ↦ ?_⟩⟩
  change (Matrix.of f * (↑U⁻¹ : Matrix ι ι K)) j i = _
  rw [← hU, Units.mul_inv, Matrix.one_apply]

end ApproxBasis
end OAI.ArithmeticGeometry.Langlands
