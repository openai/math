import OAI.CategoryTheory.DG.DerivedBimodule.Cofiber
import OAI.CategoryTheory.DG.DerivedBimodule.FilteredClasses
import OAI.CategoryTheory.FilteredDG.ModuleExtraction

/-!
Fixing a marked object in the source variable gives a column module. Its filtration quotients
determine the refinement by weight.
-/

namespace OAI.CategoryTheory.FilteredDG
open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace IndexedDG
open _root_.CategoryTheory DG BigradedDG.Morita.Pointed OAI.Algebra.BigradedComplex BigradedDG

variable {I : Type} {X Y Z : IndexedDG I}

lemma quasiFullyFaithful_named {f : X ⟶ Y} (w : WeakEq f) :
    MarkedDG.QuasiFullyFaithful (MarkedDG.strict (atMarkedSubcat f)) := by
  intro i j
  rw [funext (MarkedDG.strict_map _)]
  exact (quasi_iff_total _).mp (weakEq.mp w i j)

def hoMarked : Ho (IndexedDG I) ⥤ MarkedDG :=
  Ho.ext (markedSubcat ⋙ MarkedDG.Q) (fun _ _ _ w => (quasiFullyFaithful_named w).isIso
      Function.bijective_id)

abbrev mapMarked (f : DerivedHom X Y) : X.dg.indexed ⟶ Y.dg.indexed := hoMarked.map f

lemma mapMarked_ho (f : X ⟶ Y) : mapMarked (ho f) = MarkedDG.strict (atMarkedSubcat f) :=
  Ho.ext_map_ho _ _ _

lemma mapMarked_id : mapMarked (𝟙 (Ho.of X)) = 𝟙 _ := hoMarked.map_id _

lemma mapMarked_comp (f : DerivedHom X Y) (g : DerivedHom Y Z) :
    mapMarked (f ≫ g) = mapMarked f ≫ mapMarked g := hoMarked.map_comp f g

lemma mapMarked_obj (f : DerivedHom X Y) (i : I) : (mapMarked f).obj i = i := by
  induction f using DerivedHom.induct with
  | arr f => rw [mapMarked_ho]; rfl
  | @rev _ _ f w =>
    have e : mapMarked w.isoHo.inv ≫ MarkedDG.strict (atMarkedSubcat f) = 𝟙 _ := by
      rw [← mapMarked_ho, ← mapMarked_comp, ← w.isoHo_hom, w.isoHo.inv_hom_id, mapMarked_id]
    exact congrArg (fun g => g.obj i) e
  | comp f g h k => rw [mapMarked_comp,MarkedDG.comp_obj,Function.comp_apply,h,k]

abbrev pointedSubcat (X : IndexedDG I) (v : I) := atObject X.dg v

def pointedMap (f : DerivedHom X Y) (v : I) :
    PointedFunctor (X.pointedSubcat v) (Y.pointedSubcat v) :=
  PointedFunctor.marked _ _ (mapMarked f) (mapMarked_obj f v)

lemma pointedMap_id (v : I) : pointedMap (𝟙 (Ho.of X)) v = PointedFunctor.unit _ :=
  (PointedFunctor.marked_congr mapMarked_id).trans (PointedFunctor.marked_id _)

lemma pointedMap_comp (f : DerivedHom X Y) (g : DerivedHom Y Z) (v : I) :
    pointedMap (f ≫ g) v = pointedMap f v ≫ᵥ pointedMap g v :=
  (PointedFunctor.marked_congr (mapMarked_comp f g)).trans
    (PointedFunctor.marked_comp _ _ (mapMarked_obj f v) (mapMarked_obj g v))

lemma pointedMap_arrow {f : DerivedHom X Y} {a : Morita.QuasiFunctor X.dg Y.dg id}
    (e : a.markedMap = mapMarked f) (v : I) : pointedMap f v = a.pointed v :=
  (PointedFunctor.marked_congr e.symm).trans (PointedFunctor.marked_arrow (X := X.pointedSubcat v)
      (Y := Y.pointedSubcat v) a rfl)

lemma pointedMap_ho (f : X ⟶ Y) (v : I) :
    pointedMap (ho f) v = (Morita.toQuasiFunctor (atMarkedSubcat f)).pointed v :=
  pointedMap_arrow (mapMarked_ho f).symm _

lemma pointedMap_endAlgebra {X Y : IndexedDG Unit} (f : DerivedHom X Y) :
    pointedMap f () = (DerivedBimodule.quasiFunctorClass
        (homotopical_endAlgebra.map f)).asPointedFunctor := by
  induction f using DerivedHom.induct with
  | arr f =>
    rw [pointedMap_ho, Homotopical.map_ho, DerivedBimodule.quasiFunctorClass_ho]
    exact (Morita.AlgebraMorphismClass.asPointedFunctor_ofMorphism _).symm
  | @rev X Y f w =>
    have h :
        pointedMap w.isoHo.hom () = (DerivedBimodule.quasiFunctorClass
            (homotopical_endAlgebra.map w.isoHo.hom)).asPointedFunctor := by
      rw [WeakEq.isoHo_hom, pointedMap_ho, Homotopical.map_ho, DerivedBimodule.quasiFunctorClass_ho]
      exact (Morita.AlgebraMorphismClass.asPointedFunctor_ofMorphism _).symm
    erw [← PointedFunctor.compose_unit (pointedMap w.isoHo.inv ()),
        ← Morita.AlgebraMorphismClass.asPointedFunctor_id,
      ← DerivedBimodule.quasiFunctorClass_id, ← homotopical_endAlgebra.map_id (x := X),
      ← w.isoHo.hom_inv_id, Homotopical.map_comp, DerivedBimodule.quasiFunctorClass_comp, Morita.AlgebraMorphismClass.asPointedFunctor_comp,
      ← PointedFunctor.assoc, ← h, ← pointedMap_comp, w.isoHo.inv_hom_id, pointedMap_id, PointedFunctor.unit_compose]
  | comp f g h k =>
    rw [pointedMap_comp, Homotopical.map_comp, DerivedBimodule.quasiFunctorClass_comp,
        Morita.AlgebraMorphismClass.asPointedFunctor_comp, h, k]

end IndexedDG
end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG BigradedDG.Morita.Pointed

variable {I : Type} {c : GradingBounds}

def columnExtraction (v : I) : ModuleExtraction I where
  chosen := v
  baseDG := IndexedDG.dg
  strict f := ⟨(IndexedDG.atMarkedSubcat f).map, @(IndexedDG.atMarkedSubcat f).map_comp, (IndexedDG.atMarkedSubcat f).map_unit⟩
  strict_id _ _ _ _ := rfl
  moduleStructure _ M :=
    { act := fun i j => M.pairLeft i j v
      assoc := fun _ _ _ => M.underlying.assocLeft ..
      unit := fun _ _ => M.unital.b .. }
  linear _ _ _ p _ _ a x := p.left a x
  mapClass f := (IndexedDG.pointedMap f v).kernel
  mapClass_ho f := congrArg PointedFunctor.kernel (IndexedDG.pointedMap_ho f v)
  mapClass_id _ := congrArg PointedFunctor.kernel (IndexedDG.pointedMap_id v)
  mapClass_comp f g := congrArg PointedFunctor.kernel (IndexedDG.pointedMap_comp f g v)

lemma column_class (X : IndexedDG I) (v : I) :
    (columnExtraction v).identityClass X = (X.pointedSubcat v).basepointEvaluation := by
  let p := Morita.pointedCorepresentable X.dg v
  let t : (columnExtraction v).toModule X X.dg.diagonal ⟶ p.bimodule :=
    DerivedBimodule.leftHom (fun i => 𝟙 (X.dg.homComplex v i)) (fun _ _ _ _ => rfl)
  have q : WeakEq t := fun i _ => WeakEq.id (X.dg.homComplex v i)
  rw [PointedCategory.basepointEvaluation_eq]
  exact KernelClass.eq_of ⟨Morita.BimoduleMap.toDerivedIso t q, DFunLike.congr_fun
      (mapH_id (X := X.dg.homComplex v v)) _⟩

lemma class_corepresentable {A : Morita.IndexedCategory I} (v : I) :
    (atObject A v).basepointEvaluation = (Morita.pointedCorepresentable A v).kernelClass :=
  PointedCategory.basepointEvaluation_eq _

lemma transport_repr_eq_column {J : Type} {A : Morita.IndexedCategory I}
    {B : Morita.IndexedCategory J} {f : I → J}
    (a : Morita.QuasiFunctor A B f) (v : I) :
    (a.pointed v).kernel ≫ᶜ (atObject B (f v)).basepointEvaluation =
      (a.markedColumn v).kernelClass :=
  PointedFunctor.rightAdjoint_restrict (B.scalar _) () (a.pointedAt v)

namespace IndexedFiltered

abbrev pointedWeightZero (X : IndexedFiltered c I) (v : I) := (weightZero.obj X).pointedSubcat v

def columnClass (X : IndexedFiltered c I) (v : I) (w : Weight) :
    KernelClass (pointedWeightZero X v) atObjectUnit :=
  DerivedBimodule.zeroMark (X.column v w)

lemma columnClass_iso [DerivedBimodule.HasCofModel (IndexedFiltered c I)]
    {X Y : IndexedFiltered c I}
    (e : Ho.of X ≅ Ho.of Y) (v : I) (w : Weight) :
    columnClass X v w =
      (IndexedDG.pointedMap (homotopical_weightZero.map e.hom) v).kernel ≫ᶜ columnClass Y v w :=
  (columnExtraction v).weightClass_iso e w

end IndexedFiltered

open IndexedFiltered

lemma ComparisonData.column_hasRefinement [DerivedBimodule.HasCofModel (IndexedFiltered .graded I)]
    (R : ComparisonData I) (v : I) :
    DerivedBimodule.HasRefinement (pointedWeightZero R.secondGraded v).basepointEvaluation
      ((IndexedDG.pointedMap R.compare v).kernel ≫ᶜ ((total.obj R.first).pointedSubcat v).basepointEvaluation)
      (fun n d => R.secondGraded.columnClass v (n+1, d)) := by
  erw [← column_class, ← column_class]
  exact (columnExtraction v).hasRefinement R

namespace PointedCat

open DG.DerivedBimodule

def columnClass (X : PointedCat c) (w : Weight) :
    MarkedClass (PointedCat.weightZero.obj X) Morita.scalarAlgebra :=
  (X.column () w).zeroMark

lemma columnClass_iso [DerivedBimodule.HasCofModel (PointedCat c)] {X Y : PointedCat c}
    (e : Ho.of X ≅ Ho.of Y) (w : Weight) :
    PointedCat.columnClass X w = graphClass (PointedCat.homotopical_weightZero.map e.hom) ⋈ₘ
      PointedCat.columnClass Y w := by
  have h := IndexedFiltered.columnClass_iso e () w
  rw [IndexedDG.pointedMap_endAlgebra, endAlgebra_weightZero] at h
  exact h

end PointedCat

open DG.DerivedBimodule

lemma ComparisonData.columnClass_hasRefinement [HasCofModel (PointedCat .graded)]
    (R : ComparisonData Unit) :
    MarkedClass.HasRefinement (Morita.pointedCorepresentable R.gradedAlgebra ()).toPointedAlgebraHom
      (graphClass R.algebraComparison ⋈ₘ (Morita.pointedCorepresentable R.totalAlgebra
            ()).toPointedAlgebraHom)
      (fun n d => PointedCat.columnClass R.secondGraded (n+1, d)) := by
  have h := R.column_hasRefinement ()
  erw [IndexedDG.pointedMap_endAlgebra, class_corepresentable, class_corepresentable] at h
  exact h

lemma tensor_repr_eq_column {A B : Morita.DGAlgebra} (a : Morita.AlgebraMorphism A B) :
    a.pointedBimodule.toPointedAlgebraHom ⋈ₘ (Morita.pointedCorepresentable B
        ()).toPointedAlgebraHom = (a.markedColumn ()).toPointedAlgebraHom := by
  have h := transport_repr_eq_column a ()
  rw [class_corepresentable] at h
  exact h

end

end OAI.CategoryTheory.FilteredDG
