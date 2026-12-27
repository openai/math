module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BundleIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Incidence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Disjoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology

/-!
# Reducing Betti to pure dimension or affine models
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Function

namespace BSD.Plate.QP.ModelImpl

open scoped BSD.Common.Analytic
variable {K : Type} [Field K]

/-- Package clopen decomposition into equidimensional pieces. -/
theorem pure_models (X : QP K) :
    ∃ (I : Type) (_ : Finite I) (Y : I → QP K) (u : ∀ i, Y i ⟶ X) (n : I → ℕ),
      (∀ i, (Y i).Dim (n i)) ∧
      (X.Proj → ∀ i, (Y i).Proj) ∧
      (IsAffine X.space.scheme.left → ∀ i, IsAffine (Y i).space.scheme.left) ∧
      ∀ (r : K →+* ℂ) (M : Type) [AddCommGroup M],
        Injective (fun x i => Sing.bPull ((u i).pt r).hom.continuous M x) := by
  let I := Set.range X.dimAt
  refine ⟨I,X.dims_finite,fun i => X.piece i,fun i => X.pieceι i,Subtype.val,
    fun i => X.piece_dim i, fun h i => X.piece_proj h i,
    fun _ i => isAffine_of_isAffineHom (X.pieceι i).hom.scheme.left,?_⟩
  intro r M _ a b e
  have op (i : I) := (X.pieceι i).hom.isOpenEmbedding_app r
  have cl (i : I) := (X.pieceι i).hom.isClosedEmbedding_app r
  refine Sing.bPull_ext_clopen (fun i => (op i).isEmbedding)
    (fun i => ⟨(cl i).isClosed_range, (op i).isOpen_range⟩) ?_ a b (congrFun e)
  refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
  exact ⟨⟨_,_,X.dimAt_support x⟩,(X.piece_app _ x).mpr rfl⟩

/-- Jouanolou replacement. -/
theorem affine_model (X : QP K) :
    ∃ (Y : QP K) (u : Y ⟶ X), IsAffine Y.space.scheme.left ∧
      ∀ (r : K →+* ℂ) (M : Type) [AddCommGroup M],
        Bijective (Sing.bPull (u.pt r).hom.continuous M) := by
  obtain ⟨_,Y,u,a,h⟩ := X.jouanolou
  exact ⟨Y,u,a,h.bijective_affine⟩

end BSD.Plate.QP.ModelImpl

end OAI.NumberTheory.BirchSwinnertonDyer
