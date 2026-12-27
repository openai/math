module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ModelImpl.ModelsImpl

/-!
# Reducing Betti to pure dimension or affine models
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Function

namespace BSD.Plate.QP

variable {K : Type} [Field K]

/-- Package clopen decomposition into equidimensional pieces. -/
theorem pure_models (X : QP K) :
    ∃ (I : Type) (_ : Finite I) (Y : I → QP K) (u : ∀ i, Y i ⟶ X) (n : I → ℕ),
      (∀ i, (Y i).Dim (n i)) ∧
      (X.Proj → ∀ i, (Y i).Proj) ∧
      (IsAffine X.space.scheme.left → ∀ i, IsAffine (Y i).space.scheme.left) ∧
      ∀ (r : K →+* ℂ) (M : Type) [AddCommGroup M],
        Injective (fun x i => Sing.bPull ((u i).pt r).hom.continuous M x) := by
  exact ModelImpl.pure_models X

/-- Jouanolou replacement. -/
theorem affine_model (X : QP K) :
    ∃ (Y : QP K) (u : Y ⟶ X), IsAffine Y.space.scheme.left ∧
      ∀ (r : K →+* ℂ) (M : Type) [AddCommGroup M],
        Bijective (Sing.bPull (u.pt r).hom.continuous M) := by
  exact ModelImpl.affine_model X

end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
