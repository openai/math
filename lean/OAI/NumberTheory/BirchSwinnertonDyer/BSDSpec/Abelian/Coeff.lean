module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EndAlgebra
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianProjective

/-!
# Comparison of endomorphism coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
open BSD.Common CategoryTheory
open scoped TensorProduct

variable {R : Type} [CommRing R]

@[instance_reducible]
def homLinearEquiv (X Y : GS R) :
    (X.spec ⟶ Y.spec) ≃ₗ[ℤ] (X ⟶ Y) where
  __ := Points.homEquiv X Y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[instance_reducible]
def endEquiv (X : GS R) :
    End X.spec ≃+* End X where
  __ := Points.homEquiv X X
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def coeffEquiv (X : GS R) :
    X.spec.Coeff ≃ₐ[ℂ] ℂ ⊗[ℤ] End X :=
  Algebra.TensorProduct.congr AlgEquiv.refl
    { endEquiv X with commutes' := fun n => map_intCast (endEquiv X) n }

@[simp] theorem coeffEquiv_tmul (X : GS R) (x : ℂ) (f : End X.spec) :
    coeffEquiv X (x ⊗ₜ f) = x ⊗ₜ endEquiv X f := by rfl

@[simp] theorem coeffEquiv_symm_tmul (X : GS R) (x : ℂ) (f : End X) :
    (coeffEquiv X).symm (x ⊗ₜ f) = x ⊗ₜ (endEquiv X).symm f := by rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
