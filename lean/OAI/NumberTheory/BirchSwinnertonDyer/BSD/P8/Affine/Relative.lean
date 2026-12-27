module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Relative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Leading


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine

open BSD.Common _root_.Representation Representation IntermediateField
open scoped RepNotation

variable {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]

variable {k : Type} [Field k] [Finite k] [Places K]
    (A : AV K) (e : Gal(F/K) ≃* Γ k) [Places (M e)] [Places (N e)]
    (i : F →ₐ[M e] AlgebraicClosure (M e))
    (χ : U e →* ℂ)

open P4

theorem leading_rel (h : χ ≠ 1) (B : Basin) (j : K →+* AlgebraicClosure ℚ) :
    Relative (B.δ (A.bc j)) (twist A e i χ).L
      (((overAV (D e) A).rank : ℤ) - A.rank)
      ((overAV (D e) A).B / A.B)
      (Module.finrank ℚ (M e)) :=
  relative A e i χ h _ _ _ (P7.leading_rel B A j) (Rational.leading_bc A B j (N e))

theorem leading_ratio (h : χ ≠ 1) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      HasLead (twist A e i χ).L (((overAV (D e) A).rank : ℤ) - A.rank) c ∧
      HasLead (overAV (U e) A).euler.L (overAV (U e) A).rank d ∧
      c / d = (overAV (D e) A).B / (A.B * (overAV (U e) A).B) := by
  let B := Basin.chosen
  let j := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  refine ⟨_, _, ?_, ?_, leading_rel A e i χ h B j, Rational.leading_bc A B j (M e), ?_⟩
  · exact mul_pos (div_pos (AV.B_pos _) A.B_pos) (Real.exp_pos _)
  · exact mul_pos (AV.B_pos _) (Real.exp_pos _)
  · rw [mul_div_mul_right _ _ (Real.exp_ne_zero _), div_div]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine
