module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Additive realizations through the test embedding

There is no size restriction on additive targets: one can evaluate even
at a very large test (values in abelian groups of a larger universe),
by expressing it as a filtered colimit of ordinary tests.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

universe h p v u

variable {P : Type p} [Category.{h} P] [Preadditive P]

namespace ThroughTest

def into (P : Type p) [Category.{h} P] [Preadditive P] :
    TestAb P ⥤ P ⥤ AddCommGrpCat.{max (h+1) p v} :=
  AdditiveFunctor.forget _ _ ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{max (h+1) p v,h}

instance : PreservesFiniteColimits (into.{h,p,v} P) := by unfold into; infer_instance

variable (F : P ⥤ AddCommGrpCat.{max (h+1) p v})
abbrev J : Type (max (h+1) p v) := CostructuredArrow (into.{h,p,v} P) F
instance : IsFiltered (J F) := by unfold J; exact IsFiltered.of_hasFiniteColimits _


def evals : Obj P ⥤ J F ⥤ AddCommGrpCat.{max (h+1) p v} :=
  AdditiveFunctor.forget _ _ ⋙
  (Functor.whiskeringLeft _ _ _).obj (CostructuredArrow.proj _ _) ⋙
  (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{max (h+1) p v,h}

def ext : Obj P ⥤ AddCommGrpCat.{max (h+1) p v} := evals.{h,p,v} F ⋙ colim (J := J.{h,p,v} F) (C := AddCommGrpCat.{max (h+1) p v})

instance : PreservesFiniteLimits (ext F) := by
  have : AB5OfSize.{max h p, max (h+1) p v} AddCommGrpCat.{max (h+1) p v} :=
    AB5OfSize_shrink.{_,_,max (h+1) p v,max (h+1) p v} _
  unfold ext evals
  infer_instance

instance : PreservesFiniteColimits (ext F) := by unfold ext evals; infer_instance


abbrev dia (X : P) : J F ⥤ AddCommGrpCat.{max (h+1) p v} := (evals F).obj ((reps P).obj X)

def coc (X : P) : Cocone (dia F X) where
  pt := F.obj X
  ι := {
    app j := j.hom.app X
    naturality _ _ f := by
      erw [Functor.const_obj_map, Category.comp_id]
      exact NatTrans.congr_app (CostructuredArrow.w f) X }

def cmp : reps P ⋙ ext.{h,p,v} F ⟶ F where
  app X := colimit.desc (dia.{h,p,v} F X) (coc.{h,p,v} F X)
  naturality X Y f := by
    change colimMap ((evals.{h,p,v} F).map ((reps P).map f)) ≫ colimit.desc _ (coc.{h,p,v} F Y) = _
    apply colimit.hom_ext
    intro j
    erw [ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
    exact j.hom.naturality f

variable [F.Additive]
def nameOf {X : P} (x : F.obj X) :
    (into.{h,p,v} P).obj (TestAb.corep X) ⟶ F where
  app Y := AddCommGrpCat.ofHom {
    toFun f := F.map f.down x
    map_zero' := by change F.map 0 x = _; simp
    map_add' := by intro f g; change F.map (f.down + g.down) x = _; erw [Functor.map_add]; rfl }
  naturality _ _ g := by
    ext f
    exact ConcreteCategory.congr_hom (F.map_comp f.down g) x

def based {X : P} (x : F.obj X) : J.{h,p,v} F :=
  CostructuredArrow.mk (nameOf.{h,p,v} F x)

def take {X : P} (x : F.obj X) : ToType <| colimit (dia.{h,p,v} F X) :=
  colimit.ι (dia.{h,p,v} F X) (based.{h,p,v} F x) (ULift.up (𝟙 X))

lemma take_ι {X : P} (j : J.{h,p,v} F) (y : (dia.{h,p,v} F X).obj j) :
    take.{h,p,v} F (j.hom.app X y) = colimit.ι (dia.{h,p,v} F X) j y := by
  let b := based.{h,p,v} F (j.hom.app X y)
  let f : b ⟶ j :=
    CostructuredArrow.homMk (TestAb.send (X := X) y.down) (by
      ext Y g
      exact ConcreteCategory.congr_hom (j.hom.naturality g.down) y)
  let u : (dia.{h,p,v} F X).obj b := ULift.up (𝟙 X)
  have e : (dia.{h,p,v} F X).map f u = y := by
    change ULift.up (j.left.obj.map (𝟙 X) y.down) = _
    rw [j.left.obj.map_id]
    rfl
  have := colimit.w_apply (dia.{h,p,v} F X) f u
  rw [e] at this
  exact this.symm


instance : IsIso (cmp.{h,p,v} F) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  change IsIso (colimit.desc _ (coc.{h,p,v} F X))
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · refine Function.LeftInverse.injective (g := take.{h,p,v} F) ?_
    intro x
    have : PreservesFilteredColimitsOfSize.{max h p,max (h+1) p v} (forget AddCommGrpCat.{max (h+1) p v}) :=
      preservesFilteredColimitsOfSize_shrink.{_,max (h+1) p v,_,max (h+1) p v} _
    obtain ⟨j,y,rfl⟩ := Concrete.colimit_exists_rep (dia.{h,p,v} F X) x
    rw [colimit.ι_desc_apply]
    exact take_ι F j y
  · intro x
    refine ⟨take.{h,p,v} F x, ?_⟩
    unfold take
    erw [colimit.ι_desc_apply]
    change F.map (𝟙 X) x = x
    rw [F.map_id]
    rfl

end ThroughTest

/-- Any additive realization can, after a faithful exact embedding, be
performed through the tests by an exact functor. -/
public theorem throughTest {D : Type u} [Category.{v} D] [Abelian D] (F : P ⥤ D)
    [F.Additive] :
    ∃ (H : D ⥤ AddCommGrpCat.{max (h+1) p u v}) (G : Obj P ⥤ AddCommGrpCat.{max (h+1) p u v}),
      H.Faithful ∧ H.Additive ∧ PreservesFiniteLimits H ∧ PreservesFiniteColimits H ∧
      G.Additive ∧ PreservesFiniteLimits G ∧ PreservesFiniteColimits G ∧
      Nonempty (reps P ⋙ G ≅ F ⋙ H) := by
  let H := FM.embedding D ⋙ forget₂ _ AddCommGrpCat.{max u v} ⋙
    AddCommGrpCat.uliftFunctor.{max (h+1) p, max u v}
  have : H.Additive := Functor.additive_of_preserves_binary_products H
  exact ⟨H,ThroughTest.ext.{h,p,max u v} (F ⋙ H),
    inferInstance,inferInstance,inferInstance,inferInstance,
    Functor.additive_of_preserves_binary_products _,inferInstance,inferInstance,
    ⟨asIso (ThroughTest.cmp.{h,p,max u v} (F ⋙ H))⟩⟩

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
