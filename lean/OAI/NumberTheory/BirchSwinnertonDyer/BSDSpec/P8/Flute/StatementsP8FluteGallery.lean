module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Coefficient-field splitting

Splitting the action of a number field by its embeddings.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

open scoped TensorProduct

variable {R : Type*} [Ring R] {E : Type} [Field E] [CharZero E]

def up : ℚ ⊗[ℤ] R →ₐ[ℚ] ℂ ⊗[ℤ] R :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ ℚ ℂ) (.id ℤ R)

/-- The splitting by the embeddings. -/
structure Gallery (ρ : E →ₐ[ℚ] ℚ ⊗[ℤ] R)
    (e : (E →ₐ[ℚ] ℂ) → ℂ ⊗[ℤ] R) : Prop where
  idem (σ) : e σ * e σ = e σ
  ortho {σ τ} : σ ≠ τ → e σ * e τ = 0
  eq (x : E) : ∑ᶠ σ : E →ₐ[ℚ] ℂ, σ x • e σ = up (ρ x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute
