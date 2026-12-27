module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GroupModel.Lifting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.ExistenceImpl

/-!
# Néron models of abelian varieties

Existence results and maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory NumberField

variable {K : Type} [Field K]
variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

namespace GS

class HasNeron (G : GS K) (R : Type) [CommRing R] [Algebra R K] : Prop where
  exists_model : ∃ M : GroupModel R G, M.IsNeron

class HasFTNeron (G : GS K) (R : Type) [CommRing R] [Algebra R K] : Prop where
  exists_model : ∃ M : GroupModel R G, M.IsNeron ∧ M.scheme.FiniteType

theorem exists_neron_local (A : AV F) : ∃ M : GroupModel (LocalInt F) A.toGS,
    M.IsNeron ∧ M.scheme.FiniteType := by
  exact Neron.Impl.exists_neron_local A

instance (G : GS F) [h : G.IsAV] : G.HasFTNeron (LocalInt F) where
  exists_model := exists_neron_local ⟨G,h⟩

section
variable (G : GS K) (R : Type) [CommRing R] [Algebra R K]

instance [h : G.HasFTNeron R] : G.HasNeron R where
  exists_model := by
    obtain ⟨M,hM,_⟩ := h.exists_model
    exact ⟨M,hM⟩

theorem isNeron [h : G.HasNeron R] : (G.neron R).IsNeron :=
  neron_spec h.exists_model

instance [G.HasNeron R] : (G.neron R).scheme.IsSmooth := (G.isNeron R).smooth
instance [G.HasNeron R] : (G.neron R).scheme.Separated := (G.isNeron R).separated
instance [G.HasNeron R] : IsIso (G.neron R).generic := (G.isNeron R).iso

instance [h : G.HasFTNeron R] : (G.neron R).scheme.FiniteType where
  exists_model := by
    obtain ⟨M,hM,hf⟩ := h.exists_model
    let e := (G.isNeron R).mapIso hM (.refl _)
    obtain ⟨m,hm⟩ := hf.exists_model
    exact ⟨modelOfIso e m, hm⟩

end

variable {G H J : GS K} (R : Type) [CommRing R] [Algebra R K]
  [G.HasNeron R] [H.HasNeron R] [J.HasNeron R]

/-- Lift a morphism to Néron models. -/
def neronMap : (G ⟶ H) →+ ((G.neron R).scheme ⟶ (H.neron R).scheme) where
  toFun := (H.isNeron R).lift inferInstance
  map_zero' := GroupModel.IsNeron.lift_zero _ _
  map_add' := GroupModel.IsNeron.lift_add _ _

lemma extends_neronMap (u : G ⟶ H) :
    (G.neron R).Extends (H.neron R) u (neronMap R u) :=
  (H.isNeron R).extends_lift inferInstance _

@[simp] lemma neronMap_id : neronMap R (𝟙 G) = 𝟙 _ :=
  (G.isNeron R).lift_id

@[simp] lemma neronMap_comp (u : G ⟶ H) (v : H ⟶ J) :
    neronMap R (u ≫ v) = neronMap R u ≫ neronMap R v :=
  (J.isNeron R).lift_comp (H.isNeron R) inferInstance _ _

end GS

namespace AV

lemma localNeron_spec (A : AV F) : A.localNeron.IsNeron := A.toGS.isNeron _

variable (A B C : AV F)

instance : A.special.IsSmooth := by unfold special; infer_instance
instance : A.special.Separated := by unfold special; infer_instance
instance : A.special.FiniteType := by unfold special; infer_instance

/-- The map on special fibers induced by a homomorphism of abelian varieties. -/
def specialMap : (A.toGS ⟶ B.toGS) →+ (A.special ⟶ B.special) where
  toFun u := (GS.neronMap (LocalInt F) u).bc _
  map_zero' := by rw [map_zero]; rfl
  map_add' u v := by rw [map_add]; rfl

@[simp] lemma specialMap_id : A.specialMap A (𝟙 A.toGS) = 𝟙 _ := by
  change (GS.neronMap _ _).bc _ = _
  rw [GS.neronMap_id]
  rfl

lemma specialMap_comp (u : A.toGS ⟶ B.toGS) (v : B.toGS ⟶ C.toGS) :
    A.specialMap C (u ≫ v) = A.specialMap B u ≫ B.specialMap C v := by
  change (GS.neronMap _ _).bc _ = _
  rw [GS.neronMap_comp]
  rfl

def specialIso (e : A.toGS ≅ B.toGS) : A.special ≅ B.special where
  hom := A.specialMap B e.hom
  inv := B.specialMap A e.inv
  hom_inv_id := by rw [←specialMap_comp, e.hom_inv_id, specialMap_id]
  inv_hom_id := by rw [←specialMap_comp, e.inv_hom_id, specialMap_id]

/-- Reduction of local points. -/
def reducePts : A.toGS.pts F →+ A.special.pts (LocalRes F) :=
  (A.localNeron.scheme.extend (LocalInt F) (LocalRes F)).comp
    (AddEquiv.ofBijective _ A.localNeron_spec.bijective_points).symm.toAddMonoidHom

lemma reducePts_points (x : A.localNeron.scheme.pts (LocalInt F)) :
    A.reducePts (A.localNeron.points x) =
      A.localNeron.scheme.extend (LocalInt F) (LocalRes F) x :=
  congrArg _ ((AddEquiv.ofBijective _ A.localNeron_spec.bijective_points).symm_apply_apply x)

lemma reducePts_naturality (u : A.toGS ⟶ B.toGS) (x : A.toGS.pts F) :
    B.reducePts (u.onPts F x) = (A.specialMap B u).onPts _ (A.reducePts x) := by
  obtain ⟨x,rfl⟩ := A.localNeron_spec.bijective_points.2 x
  rw [←(GS.extends_neronMap _ u).points, reducePts_points, reducePts_points]
  exact ((GS.neronMap (LocalInt F) u).naturality _ rfl x).symm

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
