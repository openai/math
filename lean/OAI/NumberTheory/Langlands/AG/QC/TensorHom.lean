module

public import OAI.NumberTheory.Langlands.AG.QC.Tensor
public import OAI.NumberTheory.Langlands.AG.QC.HomObj

/-!
# Currying for quasi-coherent modules
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

open scoped TensorProduct

variable {k : Type} [CommRing k] {X : Space k} {M N P : QC X}
  {A : CommAlgCat.{0} k} {x : X A}

/-- Evaluation. -/
def homObjEval (E : Bund X) (N : QC X) :
    (homObj E N).tensor E.obj ⟶ N :=
  tensorLift (fun _ => LinearMap.id) fun φ h t m => happ_map φ h t m

variable {E : Bund X}

@[simp] lemma homObjEval_tmul (t : (homObj E N).obj x) (m : E.obj.obj x) :
    (homObjEval E N).app x (t ⊗ₜ m) = happ t m := rfl

/-- Currying; source bundle explicit. -/
def curry (E : Bund X) (f : M.tensor E.obj ⟶ N) : M ⟶ homObj E N :=
  homObjLift (fun x => TensorProduct.curry (f.appL x)) fun φ h m e =>
    f.naturality φ h (m ⊗ₜ e)

@[simp] lemma happ_curry (E : Bund X) (f : M.tensor E.obj ⟶ N)
    (m : M.obj x) (e : E.obj.obj x) :
    happ ((curry E f).app x m) e = f.app x (m ⊗ₜ e) := rfl

/-- Uncurrying. -/
def uncurry (g : M ⟶ homObj E N) : M.tensor E.obj ⟶ N :=
  tensorHom g (𝟙 _) ≫ homObjEval E N

@[simp] lemma uncurry_tmul (g : M ⟶ homObj E N) (m : M.obj x) (e : E.obj.obj x) :
    (uncurry g).app x (m ⊗ₜ e) = happ (g.app x m) e := rfl

@[simp] lemma uncurry_curry (E : Bund X) (f : M.tensor E.obj ⟶ N) :
    uncurry (curry E f) = f :=
  tensor_hom_ext fun _ _ _ _ => rfl

@[simp] lemma curry_uncurry (g : M ⟶ homObj E N) :
    curry E (uncurry g) = g :=
  hom_ext fun _ _ _ => happ_ext fun _ => rfl

/-- Currying as equivalence. -/
def curryEquiv (M : QC X) (E : Bund X) (N : QC X) :
    (M.tensor E.obj ⟶ N) ≃ (M ⟶ homObj E N) where
  toFun := curry E
  invFun := uncurry
  left_inv := uncurry_curry E
  right_inv := curry_uncurry

/-- Functoriality of internal Hom. -/
def homObjMap (E F : Bund X) (u : F.obj ⟶ E.obj) (v : M ⟶ N) :
    homObj E M ⟶ homObj F N :=
  curry F (tensorHom (𝟙 _) u ≫ homObjEval E M ≫ v)

@[simp] lemma happ_homObjMap (E F : Bund X) (u : F.obj ⟶ E.obj) (v : M ⟶ N)
    (t : (homObj E M).obj x) (e : F.obj.obj x) :
    happ ((homObjMap E F u v).app x t) e = v.app x (happ t (u.app x e)) := rfl

@[simp] lemma homObjMap_id (E : Bund X) (M : QC X) :
    homObjMap E E (𝟙 _) (𝟙 M) = 𝟙 _ :=
  hom_ext fun _ _ _ => happ_ext fun _ => rfl

lemma homObjMap_comp (E F G : Bund X) (u : F.obj ⟶ E.obj) (v : M ⟶ N)
    (u' : G.obj ⟶ F.obj) (v' : N ⟶ P) :
    homObjMap E F u v ≫ homObjMap F G u' v' =
      homObjMap E G (u' ≫ u) (v ≫ v') :=
  hom_ext fun _ _ _ => happ_ext fun _ => rfl

/-- Transport along isomorphisms; source bundle in forward direction. -/
@[simps hom inv]
def homObjIso (E F : Bund X) (u : E.obj ≅ F.obj) (v : M ≅ N) :
    homObj E M ≅ homObj F N where
  hom := homObjMap E F u.inv v.hom
  inv := homObjMap F E u.hom v.inv
  hom_inv_id := by simp [homObjMap_comp]
  inv_hom_id := by simp [homObjMap_comp]

/-- Dual map (contravariant). -/
abbrev dualMap (E F : Bund X) (u : E.obj ⟶ F.obj) : dual F ⟶ dual E :=
  homObjMap F E u (𝟙 _)

/-- Transport of dual by source isomorphism in forward direction. -/
abbrev dualIso (E F : Bund X) (u : E.obj ≅ F.obj) : dual E ≅ dual F :=
  homObjIso E F u (Iso.refl _)

end QC
end OAI.NumberTheory.Langlands.AG
