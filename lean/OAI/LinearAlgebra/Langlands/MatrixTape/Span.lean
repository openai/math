module

public import OAI.LinearAlgebra.Langlands.MatrixTape.Rep
public import OAI.LinearAlgebra.Langlands.SpanDim

@[expose] public section

namespace OAI.LinearAlgebra.Langlands.MatrixTape

variable {ι R : Type*} {d : ι → ℕ}

section
variable [CommSemiring R]

/-- Column linear map on blocks. -/
def colMap (α : ι → R) : Blocks d R →ₗ[R] Shape d → R where
  toFun := col α
  map_add' M N := by
    ext ⟨i, j⟩
    simp [mul_add]
  map_smul' a M := by
    ext ⟨i, j⟩
    simp [mul_left_comm a]

/-- Row linear map on blocks. -/
def rowMap (β : ι → R) : Blocks d R →ₗ[R] Shape d → R where
  toFun := row β
  map_add' M N := by
    ext ⟨i, j⟩
    simp [mul_add]
  map_smul' a M := by
    ext ⟨i, j⟩
    simp [mul_left_comm a]

end

lemma spanDim_blocksMap {L F T : Type*} [Field L] [Field F] [Finite ι]
    (σ : L →+* F) (M : T → Blocks d L) :
    spanDim F (fun t => blocksMap σ (M t)) = spanDim L M := by
  rw [← spanDim_equiv flatEquiv, ← spanDim_equiv flatEquiv M]
  exact spanDim_field_pi σ (fun t => flat (M t))

end OAI.LinearAlgebra.Langlands.MatrixTape
