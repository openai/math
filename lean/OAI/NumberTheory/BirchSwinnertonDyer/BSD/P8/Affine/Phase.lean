module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine.Relative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Leading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.LieDegree

public noncomputable section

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

theorem positive_phase (h : χ ≠ 1) :
    A.rank ≤ (overAV (D e) A).rank ∧
    0 < (overAV (D e) A).B / A.B ∧
    HasLead (twist A e i χ).L
      (((overAV (D e) A).rank : ℤ) - A.rank)
      (Complex.ofReal ((overAV (D e) A).B / A.B)) := by
  refine ⟨rank_le .., div_pos (overAV (D e) A).B_pos A.B_pos, ?_⟩
  let B := Basin.chosen
  let j := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  have bv : B.δ (A.bc j) = 0 :=
    B.δ_zero (fun _ => by rw [Basin.degree, B.lambda_zero, map_zero]) _
  simpa [Relative, bv] using leading_rel A e i χ h B j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine
