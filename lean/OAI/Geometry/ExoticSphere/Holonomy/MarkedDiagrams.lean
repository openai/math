import OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass
import OAI.CategoryTheory.DG.PointedEndomorphisms
import OAI.Geometry.ExoticSphere.Holonomy.MarkedEvaluation

/-!
A choice of objects at selected contexts permits evaluation of derived maps on marked morphisms and
vacuum endomorphisms.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Function (Bijective)
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode tensor Cochain.coh

universe u v u' v'
variable {I L : Type}
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]

open MonoidalCategory
attribute [local instance] DGCat.relativeDK

/-! Over `SplitDiagram`, put marks independently at a list of contexts. -/

def diagramLabels (x : J) : LabelTransport (SplitDiagram J DGCat) :=
  objectLabels.pull {
    obj X := (X.obj x).marked
    map f := MarkedDG.strict (f.app x)
    map_id _ := rfl
    map_comp _ _ := MarkedDG.strict_comp ..
  }

def objectFamilies (r : I → J) := LabelTransport.pi (fun i => diagramLabels (r i))

lemma objectFamilies_calm (r : I → J) : (objectFamilies r).RespectsWeakEquivalences :=
  LabelTransport.pi_calm _ fun i _ _ _ w => by
    obtain ⟨a, b, c⟩ := equivalenceOnObjectLabels ((MarkedDG.dk_strict _).mpr (w (r i)))
    exact ⟨a, @b, @c⟩

abbrev MarkedDiagram (r : I → J) := (objectFamilies r).LabeledObj

namespace MarkedDiagram

variable {r : I → J}

def mk (X : SplitDiagram J DGCat) (labels : ∀ i, (X.obj (r i)).Obj) :
    MarkedDiagram r :=
  ⟨X, labels⟩

variable {X Y Z : MarkedDiagram r}

abbrev label (X : MarkedDiagram r) (i : I) : (X.base.obj (r i)).Obj :=
  LabelTransport.LabeledObj.label X i

abbrev tag (f : X ⟶ Y) (i : I) : ArrowUnit (Y.base.obj (r i)).marked.dg :=
  f.witness i

lemma say (f : X ⟶ Y) (i : I) :
    ArrowUnit.RepresentsIso ((f.base.app (r i)).obj (X.label i)) (Y.label i) (tag f i) :=
  f.relates i

def arrow (f : X.base ⟶ Y.base)
    (h : ∀ i : I, (f.app (r i)).obj (X.label i) = Y.label i) :
    X ⟶ Y :=
  LabelTransport.strict f (funext h)

def Plain (f : X ⟶ Y) : Prop := ∀ i : I, tag f i = 1

variable (r)

def forget : MarkedDiagram r ⥤ SplitDiagram J DGCat :=
  (objectFamilies r).forget

lemma derives_forget : Homotopical (forget r) := (objectFamilies r).forget_derives

def select (k : L → I) : MarkedDiagram r ⥤ MarkedDiagram (r ∘ k) :=
  LabelTransport.reindex _ k

lemma derives_select (k : L → I) : Homotopical (select r k) :=
  LabelTransport.reindex_derives ..

section

variable {F : J ⥤ K} (s : PreservesCuts F)

def pull : MarkedDiagram (F.obj ∘ r) ⥤ MarkedDiagram r :=
  (objectFamilies r).restrict (s.pull DGCat)

lemma derives_pull : Homotopical (pull r s) :=
  (objectFamilies r).restrict_derives (s.homotopical_pull _)

theorem pass (b : DerivedAdjunction (s.pull DGCat)) {X Y : MarkedDiagram (F.obj ∘ r)}
    (hx : WeakEq (b.counit.app X.base)) (hy : WeakEq (b.r.app Y.base)) :
    Bijective ((derives_pull r s).map (x := X) (y := Y)) :=
  b.marked (objectFamilies_calm r) hx hy

end

def watch (x : J) : Evaluation (MarkedDiagram r) where
  evaluate := {
    obj X := (X.base.obj x).marked
    map f := MarkedDG.strict (f.base.app x)
    map_id _ := rfl
    map_comp _ _ := MarkedDG.strict_comp ..
  }
  ff w := ((MarkedDG.dk_strict _).mpr (w x)).qff

abbrev Spot (x : J) := (watch r x).Spot

def projectLabel (i : I) : Spot r (r i) :=
  LabelTransport.project _ i

variable {x y z : J}

def act {f : x ⟶ y} (h : Active f) : (watch r x).evaluate ⟶ (watch r y).evaluate where
  app X := MarkedDG.strict (X.base.map h)
  naturality _ _ a :=
    (MarkedDG.strict_comp ..).symm.trans ((congrArg MarkedDG.strict (a.base.natural h).symm).trans
      (MarkedDG.strict_comp ..))

def transport {f : x ⟶ y} (h : Active f) (p : Spot r x) : Spot r y :=
  (watch r x).move (watch r y) (act r h) p

abbrev labelAt (p : Spot r x) (X : MarkedDiagram r) : (X.base.obj x).Obj :=
  (watch r x).label p X

abbrev classOf (p : Spot r x) {X Y : MarkedDiagram r} (a : X ⟶ Y) :
    ArrowUnit (Y.base.obj x).marked.dg :=
  (watch r x).tag p a

lemma labelAt_transport {f : x ⟶ y} (h : Active f) (p : Spot r x) (X : MarkedDiagram r) :
    labelAt r (transport r h p) X = (X.base.map h).obj (labelAt r p X) := rfl

lemma classOf_transport {f : x ⟶ y} (h : Active f) (p : Spot r x)
    {X Y : MarkedDiagram r} (a : X ⟶ Y) :
    classOf r (transport r h p) a = (MarkedDG.strict (Y.base.map h)).arrowUnit (classOf r p a) :=
      rfl

lemma classOf_projectLabel (i : I) {X Y : MarkedDiagram r} (a : X ⟶ Y) :
    classOf r (projectLabel r i) a = tag a i := rfl

lemma spot_ext {p q : Spot r x}
    (l : ∀ X, labelAt r p X = labelAt r q X)
    (t : ∀ {X Y} (a : X ⟶ Y), classOf r p a = classOf r q a) : p = q :=
  (watch r x).ext l t

lemma transport_active_comp {f : x ⟶ y} {g : y ⟶ z} (h : Active f) (k : Active g) (p : Spot r x) :
    transport r (h.comp k) p = transport r k (transport r h p) := by
  apply spot_ext
  · intro X
    rw [labelAt_transport, labelAt_transport, labelAt_transport, SplitDiagram.map_comp]; rfl
  · intro X Y a
    rw [classOf_transport, classOf_transport, classOf_transport, SplitDiagram.map_comp,
        MarkedDG.strict_comp]
    exact MarkedDG.comp_arrowUnit ..

lemma transport_active_congr {f g : x ⟶ y} (h : Active f) (k : Active g) (p : Spot r x)
    (e : f = g) : transport r h p = transport r k p := by subst g; rfl

def emptyMark (hx : IsEmpty (Slot x)) : Spot r x where
  atObj X := (X.base.unit hx).inv.obj ()
  witness _ := 1
  relates {X Y} a := ArrowUnit.representsIso_one.mpr (by
    have e : (X.base.unit hx).inv ≫ a.base.app x = (Y.base.unit hx).inv := by
      rw [← cancel_mono (Y.base.unit hx).hom, assoc, a.base.unit, Iso.inv_hom_id, Iso.inv_hom_id]
    exact congrArg (fun f => f.obj ()) e)

  witness_id _ := rfl
  witness_comp _ _ := by rw [map_one,one_mul]

end MarkedDiagram

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Function (Bijective)
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode tensor Cochain.coh

universe u v u' v'
variable {I L : Type}
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]

open MonoidalCategory
attribute [local instance] DGCat.relativeDK

namespace Evaluation
variable {A : Type u} [Category.{v} A] [Relative A]
 (U U' V V' : Evaluation A)
 (α : U.evaluate ⟶ U'.evaluate) (β : V.evaluate ⟶ V'.evaluate)

def tensorMap : (U.tensorProduct V).evaluate ⟶ (U'.tensorProduct V').evaluate where
  app x := α.app x ⊗ₘ β.app x
  naturality x y f := by
    change (U.evaluate.map f ⊗ₘ V.evaluate.map f) ≫ (α.app y ⊗ₘ β.app y) =
      (α.app x ⊗ₘ β.app x) ≫ (U'.evaluate.map f ⊗ₘ V'.evaluate.map f)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, α.naturality, β.naturality]

lemma move_tensorProduct (p : U.Spot) (q : V.Spot) :
    (U.tensorProduct V).move (U'.tensorProduct V') (U.tensorMap U' V V' α β) (U.tensorMark V p q) =
      U'.tensorMark V' (U.move U' α p) (V.move V' β q) := by
  apply ext (U'.tensorProduct V')
  · intro; rfl
  intro x y f
  change (α.app y ⊗ₘ β.app y).arrowUnit
    (ArrowUnit.tensorCode (U.transportedLabel p f) (V.transportedLabel q f) (U.tag p f) (V.tag q f)) =
    ArrowUnit.tensorCode ((U'.evaluate.map f).obj ((α.app x).obj (U.label p x)))
      ((V'.evaluate.map f).obj ((β.app x).obj (V.label q x)))
      ((α.app y).arrowUnit (U.tag p f)) ((β.app y).arrowUnit (V.tag q f))
  have l : (α.app y).obj (U.transportedLabel p f) = _ :=
    congrArg (fun k => k.obj (U.label p x)) (α.naturality f)
  have r : (β.app y).obj (V.transportedLabel q f) = _ :=
    congrArg (fun k => k.obj (V.label q x)) (β.naturality f)
  erw [MarkedDG.tensor_arrowUnit _ _ (U.say p f) (V.say q f), l, r]
  rfl

lemma move_square (γ : U.evaluate ⟶ V.evaluate) (δ : U'.evaluate ⟶ V'.evaluate)
    (h : ∀ x, α.app x ≫ δ.app x = γ.app x ≫ β.app x) (p : U.Spot) :
    U'.move V' δ (U.move U' α p) = V.move V' β (U.move V γ p) := by
  apply V'.ext
  · intro x; exact congrArg (fun k => k.obj (U.label p x)) (h x)
  · intro x y f
    change (δ.app y).arrowUnit ((α.app y).arrowUnit (U.tag p f)) =
      (β.app y).arrowUnit ((γ.app y).arrowUnit (U.tag p f))
    rw [← MarkedDG.comp_arrowUnit, h, MarkedDG.comp_arrowUnit]

end Evaluation

namespace MarkedDiagram

variable (r : I → J) {x y z : J} {f : x ⟶ y} {g : x ⟶ z}
  (c : Cuts f g)

abbrev splitEye (y z : J) : Evaluation (MarkedDiagram r) :=
  (watch r y).tensorProduct (watch r z)

def halve : (watch r x).evaluate ⟶ (splitEye r y z).evaluate where
  app X := MarkedDG.strict (X.base.split c)
  naturality X Y a := by
    change MarkedDG.strict (a.base.app x) ≫ MarkedDG.strict (Y.base.split c)
      = MarkedDG.strict (X.base.split c) ≫ (MarkedDG.strict _ ⊗ₘ MarkedDG.strict _)
    erw [← MarkedDG.strict_comp, a.base.split, MarkedDG.strict_comp, MarkedDG.strict_tensor]

def half (p : Spot r x) : (splitEye r y z).Spot :=
  (watch r x).move _ (halve r c) p

abbrev pair (q : Spot r y) (t : Spot r z) : (splitEye r y z).Spot :=
  (watch r y).tensorMark _ q t

def Joined (p : Spot r x) (q : Spot r y) (t : Spot r z)
    {X Y : MarkedDiagram r} (a : DerivedHom X Y) : Prop :=
  (splitEye r y z).TransportsId (half r c p) (pair r q t) a

section

variable {r c} {p : Spot r x} {q : Spot r y} {t : Spot r z}
    {X Y Z : MarkedDiagram r} {a : DerivedHom X Y}

lemma Joined.comp (e : Joined r c p q t a) {b : DerivedHom Y Z}
    (d : Joined r c p q t b) :
    Joined r c p q t (a ≫ b) :=
  Evaluation.TransportsId.comp e d

lemma Joined.rev (e : Joined r c p q t a) {b : DerivedHom Y X}
    (h : a ≫ b = 𝟙 _) :
    Joined r c p q t b :=
  Evaluation.TransportsId.rev e h

lemma Joined.right (e : Joined r c p q t a) :
    (Y.base.split c).obj (labelAt r p Y) = (labelAt r q Y, labelAt r t Y) :=
  Evaluation.TransportsId.right e

/-- Propagate a joined comparison through the active terms. -/
lemma Joined.map_join (e : Joined r c p q t a)
    {x' y' z' : J} {f' : x' ⟶ y'} {g' : x' ⟶ z'} (c' : Cuts f' g')
    {d : x ⟶ x'} {l : y ⟶ y'} {m : z ⟶ z'}
    (hd : Active d) (hl : Active l) (hm : Active m)
    (u : d ≫ f' = f ≫ l) (v : d ≫ g' = g ≫ m) :
    Joined r c' (transport r hd p) (transport r hl q) (transport r hm t) a := by
  let β := (watch r y).tensorMap (watch r y') (watch r z) (watch r z')
    (act r hl) (act r hm)
  have k := (watch r x).move_square (watch r x') (splitEye r y z) (splitEye r y' z')
    (act r hd) β (halve r c) (halve r c') (fun X => by
      change MarkedDG.strict (X.base.map hd) ≫ MarkedDG.strict (X.base.split c') =
        MarkedDG.strict (X.base.split c) ≫ (MarkedDG.strict (X.base.map hl) ⊗ₘ MarkedDG.strict (X.base.map hm))
      erw [← MarkedDG.strict_comp, X.base.natural c c' hd hl hm u v,
        MarkedDG.strict_comp, MarkedDG.strict_tensor])
    p
  have h := Evaluation.TransportsId.move (splitEye r y' z') β e
  erw [← k,
    (watch r y).move_tensorProduct (watch r y') (watch r z) (watch r z')
      (act r hl) (act r hm) q t] at h
  exact h

end

lemma joined_ho (p : Spot r x) (q : Spot r y) (t : Spot r z)
    {X Y : MarkedDiagram r} (a : X ⟶ Y)
    (l : (X.base.split c).obj (labelAt r p X) = (labelAt r q X, labelAt r t X))
    (hp : classOf r p a = 1) (hq : classOf r q a = 1) (ht : classOf r t a = 1) :
    Joined r c p q t (ho a) := by
  apply Evaluation.transportsId_ho _ _ _ a l
  change (MarkedDG.strict (Y.base.split c)).arrowUnit (classOf r p a) =
    ArrowUnit.tensorCode _ _ (classOf r q a) (classOf r t a)
  rw [hp, hq, ht, map_one, ArrowUnit.tensorCode_one]

section change

variable {F : J ⥤ K} (s : PreservesCuts F)

def widen (p : Spot r x) : Spot (F.obj ∘ r) (F.obj x) :=
  (watch r x).changeLabel (derives_pull r s) p

lemma joined_pull (p : Spot r x) (q : Spot r y) (t : Spot r z)
    {X Y : MarkedDiagram (F.obj ∘ r)} (a : DerivedHom X Y) :
    Joined r c p q t ((derives_pull r s).map a) ↔
    Joined (F.obj ∘ r) (s.cuts c) (widen r s p) (widen r s q) (widen r s t) a :=
  (splitEye r y z).transportsId_pull _ _ _ _

end change

abbrev call (p p' : Spot r x) {X Y : MarkedDiagram r} (a : DerivedHom X Y) :
    Morita.CohomologyMap ((X.base.obj x).marked.dg.homComplex (labelAt r p X) (labelAt r p' X))
      ((Y.base.obj x).marked.dg.homComplex (labelAt r p Y) (labelAt r p' Y)) :=
  (watch r x).mapClass p p' a

end MarkedDiagram

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK

namespace MarkedDiagram

variable {J : Type*} [Category* J] [HasProjections J] [HasInitialNullary J]
  {I : Type} (r : I → J) {x y : J}

def vacant (x : J) : Spot r x where
  atObj X := (X.base.pointing.point x).obj ()
  witness _ := 1
  relates {X Y} a := ArrowUnit.representsIso_one.mpr
    (congrArg (fun f => f.obj ()) (X.base.pointing.compat Y.base.pointing a.base x))
  witness_id _ := rfl
  witness_comp _ _ := by rw [map_one,one_mul]

lemma labelAt_vacant (x : J) (X : MarkedDiagram r) (s : Pointing X.base) :
    labelAt r (vacant r x) X = (s.point x).obj () := by
  rw [Subsingleton.elim s X.base.pointing]; rfl

lemma classOf_vacuum (x : J) {X Y : MarkedDiagram r} (a : X ⟶ Y) :
    classOf r (vacant r x) a = 1 := rfl

lemma vacant_emptyMark (e : IsEmpty (Slot x)) : vacant r x = emptyMark r e := by
  refine spot_ext r (fun X => ?_) (fun _ => rfl)
  exact congrArg (fun f => f.obj ()) (X.base.pointing.point_eq_unit_inv e)

lemma vacant_eq_transport {f : x ⟶ y} (h : Active f) :
    vacant r y = transport r h (vacant r x) := by
  symm
  apply spot_ext
  · intro X
    exact congrArg (fun t => t.obj ()) (X.base.pointing.natural h)
  · intro X Y a
    exact map_one (MarkedDG.strict (Y.base.map h)).arrowUnit

variable {K : Type*} [Category* K] [HasProjections K] [HasInitialNullary K]
  {F : J ⥤ K}

lemma widen_vacant (s : PreservesCuts F) (x : J) :
    widen r s (vacant r x) = vacant (F.obj ∘ r) (F.obj x) := by
  refine spot_ext _ (fun X => ?_) fun _ => rfl
  exact labelAt_vacant r x ((pull r s).obj X) (X.base.pointing.pull s)

end MarkedDiagram
end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.DerivedBimodule

variable {A B C : CategoryTheory.BigradedDG.Morita.DGAlgebra}

/-- `DerivedHom` arrow on algebras read as `MarkedDG` on singleton. -/
def namedMap (f : DerivedHom A B) : A.indexed ⟶ B.indexed :=
  (representative f).markedMap

lemma eq_namedMap {f : DerivedHom A B} {F : CategoryTheory.BigradedDG.Morita.AlgebraMorphism A B} :
    F.markedMap = namedMap f ↔ Represents f F :=
  MarkedDG.marked_eq.trans ((Represents.representative f).iff_path F).symm

lemma namedMap_ho (f : A ⟶ B) : namedMap (ho f) = MarkedDG.strict f :=
  (eq_namedMap.mpr (Represents.ho f)).symm

lemma namedMap_id : namedMap (𝟙 (Ho.of A)) = 𝟙 _ :=
  (eq_namedMap.mpr (Represents.id _)).symm

lemma namedMap_comp (f : DerivedHom A B) (g : DerivedHom B C) :
    namedMap (f ≫ g) = namedMap f ≫ namedMap g :=
  (eq_namedMap.mpr ((Represents.representative f).comp (Represents.representative g))).symm

@[reassoc]
lemma namedMap_cancel {X : MarkedDG} {i : B.indexed ⟶ X} (h : MarkedDG.QuasiFullyFaithful i)
    (f : DerivedHom A B) (F : CategoryTheory.BigradedDG.Morita.AlgebraMorphism A B)
    (e : F.markedMap ≫ i = namedMap f ≫ i) : F.markedMap = namedMap f :=
  h.cancel (fun _ => rfl) e

lemma namedMap_map (f : DerivedHom A B) (x : A.cohomHom () ()) :
    (namedMap f).map x = (quasiFunctorClass f).onCohomology x :=
  DFunLike.congr_fun (Represents.representative f).hmap x

variable {I K : Type}

/-- Include an end algebra. -/
def endInclusion (X : CategoryTheory.BigradedDG.Morita.IndexedCategory I) (i : I) :
    (X.endAlgebra i).indexed ⟶ X.indexed :=
  (X.inclusion _).markedMap

lemma endInclusion_map (X : CategoryTheory.BigradedDG.Morita.IndexedCategory I) (i : I)
    (x : X.cohomHom i i) :
    (endInclusion X i).map (i := ()) (j := ()) x = x :=
  X.inclusion_apply _ _

lemma endInclusion_ff (X : CategoryTheory.BigradedDG.Morita.IndexedCategory I) (i : I) :
    MarkedDG.QuasiFullyFaithful (endInclusion X i) :=
  fun _ _ => by
    have e : (fun x => (endInclusion X i).map (i := ()) (j := ()) x) = id :=
      funext (endInclusion_map X i)
    exact (congrArg Function.Bijective e).mpr Function.bijective_id

variable {X : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
  {Y : CategoryTheory.BigradedDG.Morita.IndexedCategory K} {f : I → K}

@[reassoc]
lemma endAt_endInclusion (F : CategoryTheory.BigradedDG.Morita.QuasiFunctor X Y f) (i : I) :
    (F.endAt i).markedMap ≫ endInclusion Y (f i) = endInclusion X i ≫ F.markedMap :=
  (MarkedDG.post (F.endAt i) (Y.inclusionFunctor _) (F.res (X.inclusionFunctor _))
    (CategoryTheory.BigradedDG.Morita.Zigzag.refl _) (fun _ => CategoryTheory.BigradedDG.Morita.Zigzag.refl_cohomMap _)).trans (MarkedDG.res_marked ..)

lemma denotes_endAt {F : CategoryTheory.BigradedDG.Morita.QuasiFunctor X Y f} {i : I}
    {d : DerivedHom (X.endAlgebra i) (Y.endAlgebra (f i))} :
    Represents d (F.endAt i) ↔ namedMap d ≫ endInclusion Y (f i) = endInclusion X i ≫
      F.markedMap := by
  rw [← eq_namedMap, ← endAt_endInclusion]
  exact ⟨fun e => by rw [e], fun e => namedMap_cancel (endInclusion_ff _ _) _ _ e.symm⟩

open MonoidalCategory

abbrev markerInclusion (X : Under (𝟙_ DGCat)) :
    (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.obj X).indexed ⟶ X.right.marked :=
  endInclusion X.right.marked.dg (CategoryTheory.BigradedDG.Morita.DGAlgebra.marker X)

@[reassoc]
lemma namedMap_endInclusion {X Y : Under (𝟙_ DGCat)} (a : X ⟶ Y) :
    namedMap (ho (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map a)) ≫ markerInclusion Y =
      markerInclusion X ≫ MarkedDG.strict a.right := by
  rw [namedMap_ho]
  exact (MarkedDG.strict_comp _ _).symm.trans
    ((congrArg MarkedDG.strict (congrArg (Under.forget _).map
      (CategoryTheory.BigradedDG.Morita.DGAlgebra.pointedAdj.counit.naturality a))).trans (MarkedDG.strict_comp ..))

def endCast (X : CategoryTheory.BigradedDG.Morita.IndexedCategory I) {i j : I} (h : i = j) :
    Ho.of (X.endAlgebra i) ≅ Ho.of (X.endAlgebra j) :=
  eqToIso (by rw [h])

@[reassoc]
lemma endCast_endInclusion (X : CategoryTheory.BigradedDG.Morita.IndexedCategory I) {i j : I}
    (h : i = j) :
    namedMap (endCast X h).hom ≫ endInclusion X j = endInclusion X i := by
  cases h
  exact by change namedMap (𝟙 _) ≫ _ = _; rw [namedMap_id,id_comp]

attribute [local instance] DGCat.relativeDK

namespace MarkedDiagram
open OAI.CategoryTheory.DG.SplitDiagram

variable {J : Type} [SmallCategory J] [HasProjections J] [HasInitialNullary J]
  (r : I → J) (x : J) {P Q : MarkedDiagram r}

abbrev singleton : Unit → Spot r x := fun _ => vacant r x

private def derivedMarkedEval : Ho (MarkedDiagram r) ⥤ MarkedDG where
  obj Z := (Z.obj.base.pointing.endAlgebra.obj x).indexed
  map f := namedMap (derivedEval x (Pointing.derivedEnd _ _ ((derives_forget r).map f)))
  map_id Z := by rw [Homotopical.map_id]; erw [Pointing.derivedEnd_id, HoAction.id, namedMap_id]
  map_comp {A B C} f g := by
    rw [Homotopical.map_comp]
    erw [Pointing.derivedEnd_comp _ B.obj.base.pointing, HoAction.comp, namedMap_comp]

lemma see_vacant (f : DerivedHom P Q) :
    (watch r x).mapMarked (singleton r x) f =
      namedMap (derivedEval x (P.base.pointing.derivedEnd Q.base.pointing
            ((derives_forget r).map f))) := by
  have e (a b : MarkedDiagram r) (g : a ⟶ b) :
      (watch r x).mapMarked (singleton r x) (ho g) = (derivedMarkedEval r x).map (ho g) := by
    rw [Evaluation.mapMarked_ho]
    dsimp only [derivedMarkedEval]
    rw [Homotopical.map_ho]
    erw [Pointing.derivedEnd_ho, derivedEval_ho]
    exact ((watch r x).markedObject (singleton r x) b).qff.cancel (fun _ => rfl)
      (((watch r x).square _ _ (fun _ => rfl)).symm.trans
        (namedMap_endInclusion ((a.base.pointing.map b.base.pointing g.base).app x)).symm)
  have := Ho.naturality ((watch r x).derivedEval (singleton r x)) (derivedMarkedEval r x)
    (fun _ => 𝟙 _) (fun g => by erw [comp_id, id_comp]; exact e _ _ g) f
  erw [comp_id, id_comp] at this; exact this

abbrev markedClass (s : Pointing P.base) (u : (s.endAlgebra.obj x).cohomHom () ()) :
    (watch r x).morphismClasses P :=
  ArrowMonoid.tag (A := (P.base.obj x).marked.dg) (i := (s.point x).obj ())
    (j := (s.point x).obj ()) u

lemma representsImage_vacant (s : Pointing P.base) (t : Pointing Q.base)
    (f : DerivedHom P Q) (u : (s.endAlgebra.obj x).cohomHom () ()) :
    (watch r x).RepresentsImage (vacant r x) (vacant r x) f
      (markedClass r x s u)
      (markedClass r x t ((quasiFunctorClass (derivedEval x (s.derivedEnd t
              ((derives_forget r).map f)))).onCohomology u)) := by
  revert u
  rw [Subsingleton.elim s P.base.pointing, Subsingleton.elim t Q.base.pointing]
  intro u
  refine ⟨u, rfl, congrArg (markedClass r x Q.base.pointing) ?_⟩
  refine ((watch r x).mapMarked_map (singleton r x) f () () u).symm.trans ?_
  have := ArrowMonoid.tag_inj (same_map _ _ (see_vacant r x f) u)
  exact this.trans (namedMap_map ..)

variable (p : K → Spot r x) (i : K) (h : p i = vacant r x)

def endObjectIso (h : p i = vacant r x) (s : Pointing P.base) :
    Ho.of (s.endAlgebra.obj x) ≅ Ho.of (((watch r x).fullSubcategory p P).endAlgebra i) :=
  endCast (P.base.obj x).marked.dg
    ((labelAt_vacant r x P s).symm.trans (congrArg (fun b => labelAt r b P) h.symm))

def labelInclusion (h : p i = vacant r x) (s : Pointing P.base) :
    (s.endAlgebra.obj x).indexed ⟶ ((watch r x).fullSubcategory p P).indexed :=
  namedMap (endObjectIso r x p i h s).hom ≫ endInclusion _ i

omit [HasInitialNullary J] in
lemma spur_edge (P : MarkedDiagram r) :
    endInclusion ((watch r x).fullSubcategory p P) i ≫ (watch r x).inclusion p P =
      endInclusion (P.base.obj x).marked.dg _ :=
  (MarkedDG.strict_comp _ _).symm

@[reassoc]
lemma branchlet_edge (s : Pointing P.base) :
    labelInclusion r x p i h s ≫ (watch r x).inclusion p P =
      markerInclusion (s.pointed.obj x) := by
  rw [labelInclusion, assoc, spur_edge]
  exact endCast_endInclusion ..

@[reassoc]
lemma branchlet_square (s : Pointing P.base) (t : Pointing Q.base) (f : DerivedHom P Q) :
    namedMap (derivedEval x (s.derivedEnd t ((derives_forget r).map f))) ≫
      labelInclusion r x p i h t =
      labelInclusion r x p i h s ≫ (watch r x).mapMarked p f := by
  have m : (watch r x).Matches (watch r x) (singleton r x) p (𝟙 _) (fun _ => i) := by
    rw [show singleton r x = fun _ => p i by rw [h]]
    exact (watch r x).reindex_matches ..
  have e (Z : MarkedDiagram r) : labelInclusion r x p i h Z.base.pointing = m.arrow Z := by
    refine ((watch r x).markedObject p Z).qff.cancel (fun _ => rfl) ?_
    exact (branchlet_edge r x p i h Z.base.pointing).trans
      ((comp_id ((watch r x).inclusion (singleton r x) Z)).symm.trans (m.arrow_inclusion Z))
  rw [Subsingleton.elim s P.base.pointing, Subsingleton.elim t Q.base.pointing]
  simp only [← see_vacant, e]
  exact m.natural f

end MarkedDiagram
end Holonomy

end

end OAI.Geometry.ExoticSphere
