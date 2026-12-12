import OAI.CategoryTheory.FilteredDG.EndomorphismComparison

/-!
Evaluating a filtered diagram commutes with restriction to the graded comparison.
-/

namespace OAI

noncomputable section

open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK
open OAI.CategoryTheory.DG.SplitDiagram

variable {I J : Type} [SmallCategory I] [SmallCategory J] [HasProjections I] [HasProjections J]

namespace CategoryTheory.FilteredDG.FilteredCat

lemma derivedEval_endComparison_hom {X : SplitDiagram J DG.DGCat} (a : Pointing X) (x : J) :
    derivedEval x a.endComparisonIso.hom = 𝟙 _ := by
  refine (derivedEval_ho x _).trans ?_
  exact ho_id _

lemma derivedEval_endComparison_inv {X : SplitDiagram J DG.DGCat} (a : Pointing X) (x : J) :
    derivedEval x a.endComparisonIso.inv = 𝟙 _ := by
  rw [← (derivedEval x).id, ← Iso.inv_hom_id a.endComparisonIso, HoAction.comp,
      derivedEval_endComparison_hom]
  exact (comp_id _).symm

variable {c : GradingBounds}

lemma derivedEval_markedEndComparison {X : SplitDiagram J (FilteredCat c)} (a : Pointing X)
    (x : J) :
    derivedEval x (markedEndComparison a) = 𝟙 _ := by
  rw [markedEndComparison, markedEndMap, HoAction.comp, derivedEval_endComparison_inv,
    Homotopical.hoPostSplit_ho, derivedEval_ho]
  erw [comp_id]
  exact ho_id _

namespace ComparisonDiagram
variable [HasInitialNullary J] (R : FilteredCat.ComparisonDiagram J) (h : R.VerticallyAcyclic)

def endComparison :
    DerivedHom (markedAlgebraDiagram R.secondGrPointing.pointedFiltered)
      R.totalPointing.endAlgebra :=
  markedEndComparison R.secondGrPointing ≫ R.weightZeroPointing.derivedEnd R.totalPointing R.compare

lemma endComparison_eq :
    markedAlgebraMap (R.markedGrMap h) ≫ R.endComparison = (R.toMarked h).algebraComparison ≫
      R.totalEndMap h :=
  (R.comparison_commutes h).symm

lemma derivedEval_markedGrMap (x : J) : derivedEval x (R.markedGrMap h) = 𝟙 _ := by
  rw [markedGrMap, derivedEval_ho]
  exact ho_id _

lemma derivedEval_totalEndMap (x : J) : derivedEval x (R.totalEndMap h) = 𝟙 _ := by
  rw [totalEndMap, markedEndMap, HoAction.comp, derivedEval_endComparison_inv,
    Homotopical.hoPostSplit_ho, derivedEval_ho]
  erw [comp_id]
  exact ho_id _

lemma derivedEval_endComparison_compare (x : J) :
    derivedEval x R.endComparison = derivedEval x (R.weightZeroPointing.derivedEnd R.totalPointing
        R.compare) := by
  rw [endComparison, HoAction.comp, derivedEval_markedEndComparison]
  exact id_comp _

lemma eval_endComparison_eq_algebraMap (x : J) :
    derivedEval x R.endComparison = ((R.toMarked h).evaluate x).algebraComparison := by
  have e := congrArg (derivedEval x).map (R.endComparison_eq h)
  rw [HoAction.comp, HoAction.comp, ComparisonDiagram.derivedEval_algebraComparison,
    derivedEval_totalEndMap, derivedEval_markedAlgebraMap, derivedEval_markedGrMap] at e
  erw [Homotopical.map_id, id_comp, comp_id] at e
  exact e

end ComparisonDiagram

lemma derivedEval_derivedEnd_weightZero [HasInitialNullary J]
    {X Y : SplitDiagram J (FilteredCat c)}
    (a : Pointing X) (b : Pointing Y) (f : DerivedHom X Y) (x : J) :
    derivedEval x ((a.post (weightZero c)).derivedEnd (b.post (weightZero c))
        ((homotopical_weightZero c).hoPostSplit f)) =
      PointedCat.homotopical_weightZero.map (derivedEval x (a.pointedFilteredLift b f)) := by
  have e := congrArg (derivedEval x).map (markedEndComparison_natural a b f)
  rw [HoAction.comp, HoAction.comp, derivedEval_markedAlgebraMap, derivedEval_markedEndComparison,
      derivedEval_markedEndComparison] at e
  erw [comp_id, id_comp] at e
  exact e.symm

end CategoryTheory.FilteredDG.FilteredCat

namespace Geometry.ExoticSphere.Holonomy
open OAI.CategoryTheory.FilteredDG OAI.CategoryTheory.FilteredDG.FilteredCat

variable [HasInitialNullary I] {c : GradingBounds}
    {u : I ⥤ J} {p : PreservesCuts u}

namespace RestrictionIso
variable {X : SplitDiagram I (FilteredCat c)} {Y : SplitDiagram J (FilteredCat c)}
    (r : RestrictionIso p X Y) (a : Pointing X) (b : Pointing Y)

def onVacuum : RestrictionIso p a.pointedFiltered b.pointedFiltered :=
  (r.pointed a b).post IndexedFiltered.homotopical_markPoint

lemma app_onVacuum (x : I) :
    (r.onVacuum a b).app x = derivedEval x ((b.pull p).pointedFilteredLift a r.arrow) := rfl

lemma weightZero_endomorphisms_app (x : I) :
    ((r.post (homotopical_weightZero _)).endomorphisms (a.post _) (b.post _)).app x =
      PointedCat.homotopical_weightZero.map ((r.onVacuum a b).app x) := by
  rw [app_endomorphisms, app_onVacuum]
  exact derivedEval_derivedEnd_weightZero (b.pull p) a r.arrow x

end RestrictionIso

namespace FilteredRestriction
variable [HasInitialNullary J]
    {R : FilteredCat.ComparisonDiagram I} {S : FilteredCat.ComparisonDiagram J}
    (s : FilteredRestriction p R S)

def gradedComparison :
    RestrictionIso p R.secondGrPointing.pointedFiltered S.secondGrPointing.pointedFiltered :=
  s.bigradedDiagram.onVacuum _ _

def ungradedComparison : RestrictionIso p R.totalPointing.endAlgebra S.totalPointing.endAlgebra :=
  s.totalComparison.endomorphisms _ _

include s
lemma warm_iff (x : I) :
    IndexedFiltered.VerticallyAcyclic (S.secondGrPointing.pointedFiltered.obj (u.obj x)) ↔
      IndexedFiltered.VerticallyAcyclic (R.secondGrPointing.pointedFiltered.obj x) :=
  IndexedFiltered.verticallyAcyclic_iff (asIso (s.gradedComparison.app x))

lemma verticallyAcyclic (h : S.VerticallyAcyclic) : R.VerticallyAcyclic :=
  fun x => (s.warm_iff x).mp (h _)

lemma scroll_tip (x : I) :
    derivedEval (u.obj x) S.endComparison ≫ s.ungradedComparison.app x =
      PointedCat.homotopical_weightZero.map (s.gradedComparison.app x) ≫
        derivedEval x R.endComparison := by
  rw [S.derivedEval_endComparison_compare, R.derivedEval_endComparison_compare, gradedComparison,
      ← s.bigradedDiagram.weightZero_endomorphisms_app]
  exact (s.compare.whiskerLabels R.weightZeroPointing S.weightZeroPointing R.totalPointing
      S.totalPointing).app x

end FilteredRestriction

variable {A : Atlas} [HasInitialNullary (AtlasContexts A)]
    {Z : SplitDiagram (AtlasContexts A) DGCat}

structure FilteredComparison (z : Pointing Z) extends FilteredCat.ComparisonDiagram
    (AtlasContexts A) where
  first_stable : StableSegal first
  second_stable : StableSegal second
  balmy : toComparisonDiagram.VerticallyAcyclic
  realize : DerivedHom toComparisonDiagram.totalDiagram Z
  iso : IsIso (toComparisonDiagram.totalPointing.derivedEnd z realize)

variable {z : Pointing Z}

def FilteredComparison.ray (l : FilteredComparison z) :
    DerivedHom l.totalPointing.endAlgebra z.endAlgebra :=
  l.totalPointing.derivedEnd z l.realize

instance (l : FilteredComparison z) : IsIso l.ray := l.iso

variable {V : SplitDiagram (AtlasContexts A) CategoryTheory.BigradedDG.Morita.DGAlgebra}
    {T : SplitDiagram (AtlasContexts A) (FilteredCat .bigraded)}

structure GradedLift (z : Pointing Z) (t : Pointing T)
    (q : DerivedHom V z.endAlgebra) (cap : DerivedHom V (markedAlgebraDiagram t.pointedFiltered))
      extends FilteredComparison z where
  gradedPointingMap : DerivedHom t.pointedFiltered toFilteredComparison.secondGrPointing.pointedFiltered
  [gradedPointingMap_isIso : IsIso gradedPointingMap]
  comparison_eq : cap ≫ markedAlgebraMap gradedPointingMap ≫ toFilteredComparison.endComparison ≫ toFilteredComparison.ray = q

attribute [instance] GradedLift.gradedPointingMap_isIso

namespace GradedLift
variable {t : Pointing T} {q : DerivedHom V z.endAlgebra}
  {cap : DerivedHom V (markedAlgebraDiagram t.pointedFiltered)}
    (f : GradedLift z t q cap)

lemma lift_at_obj (x : AtlasContexts A) :
    derivedEval x cap ≫ PointedCat.homotopical_weightZero.map (derivedEval x f.gradedPointingMap) ≫
      derivedEval x f.endComparison ≫ derivedEval x f.ray =
      derivedEval x q := by
  have e := congrArg (derivedEval x).map f.comparison_eq
  simpa only [HoAction.comp, derivedEval_markedAlgebraMap] using e

end GradedLift

variable {C Y : SplitDiagram (AtlasContexts A) DGCat}

def gradedRestriction (c : Pointing C) (t : Pointing T)
    (rise : DerivedHom C (postObj (weightZero _) T)) :
    DerivedHom c.endAlgebra (markedAlgebraDiagram t.pointedFiltered) :=
  c.derivedEnd (t.post _) rise ≫ inv (markedEndComparison t)

instance (c : Pointing C) (t : Pointing T) (rise : DerivedHom C (postObj (weightZero _) T))
    [IsIso rise] :
    IsIso (gradedRestriction c t rise) := by unfold gradedRestriction; infer_instance

lemma evaluation_gradedRestriction (c : Pointing C) (t : Pointing T)
    (rise : DerivedHom C (postObj (weightZero _) T))
    (x : AtlasContexts A) :
    derivedEval x (gradedRestriction c t rise) = derivedEval x (c.derivedEnd (t.post _) rise) := by
  have h : gradedRestriction c t rise ≫ markedEndComparison t = c.derivedEnd (t.post _) rise := by
    rw [gradedRestriction, assoc, IsIso.inv_hom_id, comp_id]
  have e := congrArg (derivedEval x).map h
  rw [HoAction.comp, derivedEval_markedEndComparison] at e
  exact (comp_id _).symm.trans e

end Geometry.ExoticSphere.Holonomy

end

end OAI
