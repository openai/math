module

public import OAI.NumberTheory.Langlands.AG.QC.TensorIso

/-!
# Tensor functors
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

variable {k : Type} [CommRing k] {X : Space k} {M N : QC X}

/-- Tensor on the right. -/
@[instance_reducible, simps obj map]
def tensorRight (N : QC X) : QC X ⥤ QC X where
  obj M := M.tensor N
  map f := tensorHom f (𝟙 _)
  map_id M := tensorHom_id ..
  map_comp f g := by rw [← tensorHom_comp, Category.id_comp]

/-- Tensor on the left. -/
@[instance_reducible, simps obj map]
def tensorLeft (M : QC X) : QC X ⥤ QC X where
  obj N := M.tensor N
  map f := tensorHom (𝟙 _) f
  map_id N := tensorHom_id ..
  map_comp f g := by rw [← tensorHom_comp, Category.id_comp]

/-- Right tensor unit. -/
def tensorRightUnit (X : Space k) : tensorRight (unit X) ≅ 𝟭 _ :=
  NatIso.ofComponents tensorRid (fun f => tensorRid_natural f)

/-- Iterated right tensor. -/
def tensorRightComp (N P : QC X) :
    tensorRight N ⋙ tensorRight P ≅ tensorRight (N.tensor P) :=
  NatIso.ofComponents (fun M => tensorAssoc M N P) (fun f => by
    have h := tensorAssoc_natural f (𝟙 N) (𝟙 P)
    rw [tensorHom_id] at h
    exact h)

/-- Comparison between left and right tensor. -/
def tensorLeftIsoRight (M : QC X) : tensorLeft M ≅ tensorRight M :=
  NatIso.ofComponents (tensorComm M) (fun f => tensorComm_natural (𝟙 M) f)

/-- Map the right tensor factor. -/
@[simps app]
def tensorRightMap (f : M ⟶ N) : tensorRight M ⟶ tensorRight N where
  app _ := tensorHom (𝟙 _) f
  naturality _ _ g := by
    simp [← tensorHom_comp]

/-- Functoriality of right tensor. -/
@[simps obj map]
def tensorRightFunctor (X : Space k) : QC X ⥤ (QC X ⥤ QC X) where
  obj := tensorRight
  map := tensorRightMap
  map_id _ := by ext P : 2; exact tensorHom_id ..
  map_comp f g := by ext P : 2; simp [← tensorHom_comp]

/-- Transport the right tensor factor. -/
def tensorRightIso (e : M ≅ N) : tensorRight M ≅ tensorRight N :=
  (tensorRightFunctor _).mapIso e

@[simp] lemma tensorRightIso_hom (e : M ≅ N) :
    (tensorRightIso e).hom = tensorRightMap e.hom := rfl

@[simp] lemma tensorRightIso_inv (e : M ≅ N) :
    (tensorRightIso e).inv = tensorRightMap e.inv := rfl

@[simp] lemma tensorRightUnit_hom_app (M : QC X) :
    (tensorRightUnit X).hom.app M = (tensorRid M).hom := rfl

@[simp] lemma tensorRightUnit_inv_app (M : QC X) :
    (tensorRightUnit X).inv.app M = (tensorRid M).inv := rfl

@[simp] lemma tensorRightComp_hom_app (N P : QC X) (M : QC X) :
    (tensorRightComp N P).hom.app M = (tensorAssoc M N P).hom := rfl

@[simp] lemma tensorRightComp_inv_app (N P : QC X) (M : QC X) :
    (tensorRightComp N P).inv.app M = (tensorAssoc M N P).inv := rfl

@[simp] lemma tensorLeftIsoRight_hom_app (N : QC X) (M : QC X) :
    (tensorLeftIsoRight N).hom.app M = (tensorComm N M).hom := rfl

@[simp] lemma tensorLeftIsoRight_inv_app (N : QC X) (M : QC X) :
    (tensorLeftIsoRight N).inv.app M = (tensorComm N M).inv := rfl

end QC
end OAI.NumberTheory.Langlands.AG
