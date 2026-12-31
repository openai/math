module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Action on algebra maps by postcomposition
-/

@[expose] public section

namespace OAI.Algebra.Langlands

variable {R : Type*} [CommSemiring R]
variable (F : Type*) [Semiring F] [Algebra R F]
variable {E : Type*} [Semiring E] [Algebra R E]

/-- Postcomposition action. -/
def algPerm : (E ≃ₐ[R] E) →* Equiv.Perm (F →ₐ[R] E) where
  toFun σ := {
    toFun := σ.toAlgHom.comp
    invFun := σ.symm.toAlgHom.comp
    left_inv := fun φ => AlgHom.ext fun x => σ.symm_apply_apply (φ x)
    right_inv := fun φ => AlgHom.ext fun x => σ.apply_symm_apply (φ x)
  }
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma algPerm_apply (σ : E ≃ₐ[R] E) (φ : F →ₐ[R] E) (x : F) :
    algPerm F σ φ x = σ (φ x) := rfl

@[simp] lemma algPerm_symm_apply (σ : E ≃ₐ[R] E) (φ : F →ₐ[R] E) (x : F) :
    (algPerm F σ).symm φ x = σ.symm (φ x) := rfl

end OAI.Algebra.Langlands
