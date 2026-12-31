module

public import OAI.NumberTheory.Langlands.DG.Cpx
public import OAI.NumberTheory.Langlands.DG.Hull
import OAI.NumberTheory.Langlands.DG.ActionLin
import OAI.NumberTheory.Langlands.DG.MapTrans
import OAI.NumberTheory.Langlands.DG.TwHull
import OAI.NumberTheory.Langlands.DG.StableDiag
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.TriCat.StableImage
public import OAI.NumberTheory.Langlands.DG.FullDom
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import OAI.NumberTheory.Langlands.DG.Pointwise


noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open _root_.CategoryTheory

namespace cpx

variable (C : Type) (D : Type*) [Category.{0} C] [Category.{0} D]
    [Preadditive C] [Preadditive D]

@[expose] public section

abbrev AFun := FullDom (fun F : C ⥤ D => F.Additive)

variable {C}

@[instance_reducible]
def eval (X : C) : AFun C D ⥤ D :=
  FullDom.inc _ ⋙ (evaluation _ _).obj X

instance (X : C) : (eval D X).Additive := ⟨fun {_ _ _ _} => rfl⟩

variable {D}

instance (F : AFun C D) : F.val.Additive := F.ok

end

variable {C D}
namespace EvalAction

variable (D)

def app {X Y : C} (f : X ⟶ Y) : eval D X ⟶ eval D Y where
  app F := F.val.map f
  naturality F G α := (NatTrans.naturality (show F.val ⟶ G.val from α) f).symm

theorem app_id (X : C) : app D (𝟙 X) = 𝟙 _ :=
  NatTrans.ext (funext fun F => F.val.map_id _)

theorem app_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    app D (f ≫ g) = app D f ≫ app D g :=
  NatTrans.ext (funext fun F => F.val.map_comp f g)

theorem app_add {X Y : C} (f g : X ⟶ Y) :
    app D (f+g) = app D f + app D g :=
  NatTrans.ext (funext fun F => F.val.map_add)

variable [Linear ℚ C] [Linear ℚ D]
variable (C)


@[instance_reducible]
def act : ActionLin C (cpx (AFun C D)) (cpx D) where
  obj X := map (eval D X)
  map f := mapTrans (app D f)
  map_id X b := by rw [app_id,mapTrans_id]
  map_comp f g b := by rw [app_comp,mapTrans_comp]
  map_add f g b := by rw [app_add,mapTrans_add]

variable {C D}

@[instance_reducible]
def common (F : AFun C D) : Strict (lin C) (cpx D) :=
  (tw.ι (lin D)).comp (lin.map F.val)

set_option backward.isDefEq.respectTransparency.types false in
def fromFlip (F : AFun C D) :
    Strict.Trans ((act C D).flip (single _ F)) (common F) where
  app X := mappedSingle (eval (C := C) D X) F
  nat {X Y} f := congrArg Subtype.val (mappedSingle_nat (app (C := C) D (X := X) (Y := Y) f) F)

def fromMap (F : AFun C D) :
    Strict.Trans ((map F.val).comp (tw.ι (lin C))) (common F) where
  app X := mappedSingle F.val X
  nat {X Y} f := congrArg Subtype.val (mappedSingle_app F.val (X := X) (Y := Y) f)


set_option backward.isDefEq.respectTransparency.types false in
theorem flip_iso (F : AFun C D) : IsIso (fromFlip F).enh := by
  apply isIso_of_atV
  intro X
  rw [Strict.Trans.atV_enh]
  change IsIso (mappedSingleIso (eval (C := C) D X) F).hom
  infer_instance

theorem map_iso (F : AFun C D) : IsIso (fromMap F).enh := by
  apply isIso_of_atV
  intro X
  rw [Strict.Trans.atV_enh]
  change IsIso (mappedSingleIso F.val X).hom
  infer_instance

theorem compare (F : AFun C D) :
    Nonempty ((act C D).strict.obj (single _ F) ≅
      (map F.val).enh.comp (tw.ι (lin C)).enh) := by
  rw [← Strict.comp_enh]
  have := flip_iso F
  have := map_iso F
  exact ⟨asIso (fromFlip F).enh ≪≫ (asIso (fromMap F).enh).symm⟩




theorem lift {A B T : TriCat} (p : B ⥤ T) (f : A ⥤ T)
    (hp : TriCat.Exact p) (hf : TriCat.Exact f) (eqv : p.IsEquivalence) :
    ∃ g : A ⥤ B, TriCat.Exact g ∧ ∀ X, Nonempty (p.obj (g.obj X) ≅ f.obj X) := by
  let q := p.asEquivalence.inverse
  let e : (f ⋙ q) ⋙ p ≅ f :=
    Functor.isoWhiskerLeft f p.asEquivalence.counitIso
  have ex := hf.of_iso e.symm
  exact ⟨f ⋙ q, fun _ _ _ _ _ t => hp.reflect_tri (ex t), fun X => ⟨e.app X⟩⟩


theorem liftStrict {A B T : DGCat} [Stable A] [Stable B] [Stable T]
    (p : Strict B T) (f : Strict A T) (eqv : p.QEquiv) :
    ∃ g : A.Obj ⥤ B.Obj, TriCat.Exact (C := A.triCat) (D := B.triCat) g ∧
      ∀ X, Nonempty (p.obj (g.obj X) ≅ f.obj X) :=
  lift (A := A.triCat) (B := B.triCat) (T := T.triCat) p.h f.h p.exact f.exact eqv.isEquivalence

theorem reflect_iso {B T : DGCat} (p : Strict B T) (q : p.QFF) {X Y}
    (i : p.obj X ≅ p.obj Y) : Nonempty (X ≅ Y) := by
  have := q.full
  have := q.faithful
  exact ⟨p.h.preimageIso i⟩

@[instance_reducible]
def pre (C : Type) (D : Type*) [Category.{0} C] [Preadditive C] [Linear ℚ C]
    [Category.{0} D] [Preadditive D] [Linear ℚ D] :
    Strict (cpx C ⇉ cpx D) (lin C ⇉ cpx D) :=
  (tw.ι (lin C)).enh.pre (cpx D)

theorem pre_q [MoritaLaw] : (pre C D).QEquiv :=
  (tw.pre_ι _ _).2

theorem single_iso [MoritaLaw] (H : Enh (cpx C) (cpx D)) (F : AFun C D)
    (i : (pre C D).obj H ≅ (act C D).strict.obj (single _ F)) (X) :
    Nonempty (H.ob X ≅ (map F.val).obj X) := by

  obtain ⟨j⟩ : Nonempty (H ≅ (map F.val).enh) :=
    reflect_iso (pre C D) pre_q.1 (i ≪≫ (compare F).some)
  exact ⟨(vert _ (K := (cpx C).bar) X).h.mapIso j⟩

theorem stable_obj (H : Enh (cpx C) (cpx D)) (Y)
    (i : (pre C D).obj H ≅ (act C D).strict.obj Y)
    (X : (cpx C).Obj)
    {p : (cpx D).Obj → Prop} (h : (cpx D).triCat.Stable p)
    (cell : ∀ j, p ((map (eval D (X.cell j))).obj Y)) :
    p (H.ob X) := by
  refine tw.stable_of_terms (h.comap H.exact) X (fun j => ?_)
  let e := (vert _ (K := (lin C).bar) (X.cell j)).h.mapIso i
  exact h.via_iso e.symm (cell j)

end EvalAction


open EvalAction

variable (D) [Linear ℚ C] [Linear ℚ D]

/-- Evaluating a complex of additive functors on a complex. The resulting
operation is exact; membership in a stable class follows already from
evaluations on each cell. -/
public theorem exact_eval [MoritaLaw] (X : (cpx C).Obj) :
    ∃ v : (cpx (AFun C D)).Obj ⥤ (cpx D).Obj,
      TriCat.Exact (C := (cpx (AFun C D)).triCat) (D := (cpx D).triCat) v ∧
      (∀ F : AFun C D, Nonempty (v.obj (single _ F) ≅ (map F.val).obj X)) ∧
      ∀ {p : (cpx D).Obj → Prop}, (cpx D).triCat.Stable p →
        ∀ Y, (∀ j, p ((map (eval D (X.cell j))).obj Y)) → p (v.obj Y) := by
  obtain ⟨g,ex,i⟩ := liftStrict (pre C D) (act C D).strict pre_q
  exact ⟨g ⋙ (vert _ (K := (cpx C).bar) X).h,
    ex.comp (vert _ _).exact,
    fun F => single_iso (g.obj _) F (i _).some X,
    fun h Y => stable_obj (g.obj Y) Y (i _).some X h⟩

end cpx
end OAI.NumberTheory.Langlands.DG
