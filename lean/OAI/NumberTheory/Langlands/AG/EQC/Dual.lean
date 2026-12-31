module

public import OAI.NumberTheory.Langlands.AG.EQC.Tensor
public import OAI.NumberTheory.Langlands.AG.EQC.Preadditive
public import OAI.NumberTheory.Langlands.AG.QC.DualIso

/-!
# Duality for equivariant vector bundles
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.EQC

variable {k : Type} [CommRing k]
variable {X Y : Space k} {G : GD X} {H : GD Y}
variable {M N P : EQC G}

open scoped TensorProduct

variable {E F : Bund G} {A : CommAlgCat.{0} k} {x y : X A} {a : G.arr A}

instance : (forget G).ReflectsIsomorphisms where
  reflects f h := by
    let e := asIso ((forget G).map f)
    exact (mkIso e f.app_act).isIso_hom

/-- Evaluation. -/
def homObjEval (E : Bund G) (N : EQC G) : (homObj E N).tensor E.obj ⟶ N :=
  ⟨QC.homObjEval _ _, by
    intro A x y a h t
    induction t using TensorProduct.inductionOn with
    | tmul f e => exact happ_act E N h f e
    | add _ _ hi hj => rw [map_add, QC.Hom.app_add, QC.Hom.app_add, map_add, hi, hj]⟩

def curry (E : Bund G) (f : M.tensor E.obj ⟶ N) : M ⟶ homObj E N :=
  ⟨QC.curry E.val f.hom, by
    intro A x y a h m
    apply QC.happ_ext
    intro e'
    obtain ⟨e, rfl⟩ := (E.obj.act_bij h).2 e'
    rw [happ_act]
    exact f.app_act h (m ⊗ₜ e)⟩

def uncurry (f : M ⟶ homObj E N) : M.tensor E.obj ⟶ N :=
  tensorHom f (𝟙 _) ≫ homObjEval E N

lemma curry_hom (E : Bund G) (f : M.tensor E.obj ⟶ N) :
    (curry E f).hom = QC.curry E.val f.hom := rfl

lemma uncurry_hom (f : M ⟶ homObj E N) :
    (uncurry f).hom = QC.uncurry f.hom := rfl

@[simp] lemma curry_uncurry (f : M ⟶ homObj E N) :
    curry E (uncurry f) = f := hom_ext (QC.curry_uncurry _)

@[simp] lemma uncurry_curry (E : Bund G) (f : M.tensor E.obj ⟶ N) :
    uncurry (curry E f) = f := hom_ext (QC.uncurry_curry _ _)

def homObjMap (E F : Bund G) (u : F.obj ⟶ E.obj) (v : M ⟶ N) :
    homObj E M ⟶ homObj F N :=
  curry F (tensorHom (𝟙 _) u ≫ homObjEval E M ≫ v)

lemma homObjMap_hom (E F : Bund G) (u : F.obj ⟶ E.obj) (v : M ⟶ N) :
    (homObjMap E F u v).hom = QC.homObjMap E.val F.val u.hom v.hom := rfl

def homObjIso (E F : Bund G) (u : E.obj ≅ F.obj) (v : M ≅ N) : homObj E M ≅ homObj F N :=
  mkIso (QC.homObjIso E.val F.val ((forget G).mapIso u) ((forget G).mapIso v))
    (homObjMap E F u.inv v.hom).app_act

def dualMap (E F : Bund G) (u : E.obj ⟶ F.obj) : dual F ⟶ dual E :=
  homObjMap F E u (𝟙 _)

lemma dualMap_hom (E F : Bund G) (u : E.obj ⟶ F.obj) :
    (dualMap E F u).hom = QC.dualMap E.val F.val u.hom := rfl

def dualIso (E F : Bund G) (u : E.obj ≅ F.obj) : dual E ≅ dual F :=
  homObjIso E F u (.refl _)

def Bund.dual (E : Bund G) : Bund G := ⟨EQC.dual E, QC.dual_isBundle _⟩

def bidualIso (E : Bund G) : E.obj ≅ dual E.dual :=
  mkIso (QC.bidualIso E.val) (by
    intro A x y a h e
    apply QC.happ_ext
    intro t'
    obtain ⟨t, rfl⟩ := (E.dual.obj.act_bij h).2 t'
    rw [happ_act]
    exact happ_act E _ h t e)

lemma bidualIso_natural (E F : Bund G) (u : E.obj ⟶ F.obj) :
    u ≫ (bidualIso F).hom =
      (bidualIso E).hom ≫ dualMap F.dual E.dual (dualMap E F u) :=
  hom_ext (QC.bidualIso_natural E.val F.val u.hom)

def dualTensorIso (E : Bund G) (N : EQC G) : (dual E).tensor N ≅ homObj E N :=
  mkIso (QC.dualTensorIso E.val N.val) (by
    intro A x y a h t
    induction t using TensorProduct.inductionOn with
    | add _ _ hi hj => rw [map_add, QC.Hom.app_add, QC.Hom.app_add, map_add, hi, hj]
    | tmul φ n =>
      apply QC.happ_ext
      intro e'
      obtain ⟨e, rfl⟩ := (E.obj.act_bij h).2 e'
      rw [happ_act, tensor_act_tmul, QC.happ_dualTensorIso, QC.happ_dualTensorIso, happ_act]
      exact (map_smul (N.act h) (QC.happ φ e : A) n).symm)

lemma dualTensorIso_natural (E F : Bund G) (u : E.obj ⟶ F.obj) (v : M ⟶ N) :
    tensorHom (dualMap E F u) v ≫ (dualTensorIso E N).hom =
      (dualTensorIso F M).hom ≫ homObjMap F E u v :=
  hom_ext (QC.dualTensorIso_natural E.val F.val u.hom v.hom)

lemma homObjMap_comp (E F D : Bund G) (u : F.obj ⟶ E.obj) (v : M ⟶ N)
    (u' : D.obj ⟶ F.obj) (v' : N ⟶ P) :
    homObjMap E F u v ≫ homObjMap F D u' v' =
      homObjMap E D (u' ≫ u) (v ≫ v') :=
  hom_ext (QC.homObjMap_comp E.val F.val D.val u.hom v.hom u'.hom v'.hom)

@[simp] lemma dualMap_zero (E F : Bund G) : dualMap E F 0 = 0 := by
  ext A x φ
  apply QC.happ_ext
  intro e
  change QC.happ φ 0 = QC.happ 0 e
  rw [QC.happ_zero, QC.zero_happ]

lemma dualMap_comp (E F D : Bund G) (u : E.obj ⟶ F.obj) (v : F.obj ⟶ D.obj) :
    dualMap E D (u ≫ v) = dualMap F D v ≫ dualMap E F u := rfl

@[simp] lemma curry_zero (E : Bund G) :
    curry E (0 : M.tensor E.obj ⟶ N) = 0 := by
  ext
  apply QC.happ_ext
  intro e
  exact (QC.zero_happ _).symm

@[simp] lemma uncurry_zero :
    uncurry (0 : M ⟶ homObj E N) = 0 := by
  simpa only [curry_zero] using uncurry_curry E (0 : M.tensor E.obj ⟶ N)

lemma curry_comp (E : Bund G) (u : M ⟶ N) (v : N.tensor E.obj ⟶ P) :
    curry E (tensorHom u (𝟙 _) ≫ v) = u ≫ curry E v := rfl

lemma curry_post (E : Bund G) (u : M.tensor E.obj ⟶ N) (v : N ⟶ P) :
    curry E (u ≫ v) = curry E u ≫ homObjMap E E (𝟙 _) v := rfl

end OAI.NumberTheory.Langlands.AG.EQC
