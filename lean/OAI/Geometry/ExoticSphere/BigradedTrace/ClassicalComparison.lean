import OAI.Geometry.ExoticSphere.BigradedTrace.DiagramLocalization
import OAI.Geometry.ExoticSphere.BigradedTrace.FilteredComparison

/-!
Restriction of the filtered comparison to the base layer gives the classical diagram and its
comparison map.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open JetCharts JetBounds OAI.CategoryTheory.DG.DerivedBimodule
open Incidence Decomposition Skein.EnhancedSewing Charge.Collar SlotAction
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass (comp_algebraMap id_algebraMap)
attribute [local irreducible] Morita.QuasiFunctor.compose

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {H : Morita.PerfectHulls} {b : CylinderOps} {R : PhasedCategories}
  {D : AnnularWords.AnnularModel R b} {L : CurrentCharacterization}
variable {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd D.models R) ()}
  {F : CollarData H b pin P}
variable {T : JetRealization L D} {Z : AnnularWords.AnnulusInTorus D.models}
  {j : IntegrationFiltration T Z}
variable {c : SurfaceAlgebras} {a : c.Layers} {k : GenericLocalization F}
  {m : AnnularComparison a j pin}
attribute [local instance] pureDegreeLeg

open OAI.CategoryTheory.FilteredDG
namespace FilteredComparison
variable (w : FilteredComparison k m)

abbrev identifyBase (b : HandleColors) :=
  (w.layerChart b).base ≪≫ (w.run b).algebraIso

abbrev identifyTotal (b : HandleColors) :=
  ((SplitDiagram.derivedEval ctx⟦b⟧).functor.mapIso w.handleDiagramIso) ≪≫
    asIso (k.raw.restrictHandles.label b)

def classic : LabeledDiagram (c.algebra ∘ shape) where
  diagram := SplitDiagram.postObj IndexedDG.endAlgebra (SplitDiagram.postObj IndexedFiltered.zeroPiece w.ribbon.first)
  segal := (w.segal1.post IndexedFiltered.homotopical_zeroPiece).post IndexedDG.homotopical_endAlgebra
  label b := (w.identifyBase b).inv
  iso _ := Iso.isIso_inv _

def actual : LabeledDiagram (rawTargets F ∘ HandleColors.includeColor) where
  diagram := w.ribbon.totalAlgebra
  segal := (w.segal1.post IndexedFiltered.homotopical_total).post IndexedDG.homotopical_endAlgebra
  label b := (w.identifyTotal b).hom
  iso _ := Iso.isIso_hom _

def compare : DiagramMap w.classic w.actual where
  f := (SplitDiagram.post _ IndexedDG.endAlgebra).map w.ribbon.zeroIncl

lemma inv_classic (b) :
    inv (w.classic.label b) = (w.identifyBase b).hom := by
  rw [← cancel_mono (w.classic.label b), IsIso.inv_hom_id]
  exact (w.identifyBase b).hom_inv_id.symm

lemma comparison_eq_realization (b : HandleColors) : w.compare.run b = w.realization b := by
  rw [DiagramMap.run, w.inv_classic, realization, (w.run b).algebraComparison_eq, identifyBase,
      Iso.trans_hom,
    _root_.CategoryTheory.Category.assoc, _root_.CategoryTheory.Category.assoc]
  rfl

theorem slotMap_eq :
    quasiFunctorClass (w.compare.run .band) = comparisonToVacuum m := by
  rw [comparison_eq_realization]; exact w.slot_agreement

lemma comparison_natural {x y : HandleColors} {f : ctx⟦x⟧ ⟶ ctx⟦y⟧}
    (h : Active f) :
    PointedCat.homotopical_weightZero.map (ho (w.ribbon.secondGraded.map h)) ≫
      (w.run y).algebraIso.hom =
      (w.run x).algebraIso.hom ≫ ho (w.classic.diagram.map h) := by
  have t := (w.ribbon.compatible_active h).algebraIso
  rw [Homotopical.map_ho (d := IndexedFiltered.homotopical_secondGr), Homotopical.map_ho
      (d := PointedCat.homotopical_zeroPiece)] at t
  exact t

lemma classic_run {x y : HandleColors} {f : ctx⟦x⟧ ⟶ ctx⟦y⟧}
    (h : Active f) :
    w.classic.run h =
      (w.layerChart x).base.hom ≫
      PointedCat.homotopical_weightZero.map (ho (w.ribbon.secondGraded.map h)) ≫
        (w.layerChart y).base.inv := by
  rw [LabeledDiagram.run, w.inv_classic]
  change _ ≫ _ ≫ (w.identifyBase y).inv = _
  rw [identifyBase, identifyBase, Iso.trans_hom, Iso.trans_inv,
      _root_.CategoryTheory.Category.assoc,
    ← _root_.CategoryTheory.Category.assoc (w.run x).algebraIso.hom, ← w.comparison_natural,
    _root_.CategoryTheory.Category.assoc, Iso.hom_inv_id_assoc]

private lemma collar_jetCoeff {X Y : PointedCat .bigraded}
    (x : LayerChart a .annulus X) (y : LayerChart a .pants Y)
    (j) (g : DerivedHom X Y) (h : x.CollarCompatibility y j g) (n) :
    (quasiFunctorClass (x.base.hom ≫ PointedCat.homotopical_weightZero.map g ≫
          y.base.inv)).algebraMap
        ((c.legSeries .annulus 0).coefficient n) = (c.legSeries .pants j).coefficient n := by
  have s := h.preserves_jetCoeff n
  rw [LayerChart.jetCoeff, LayerChart.jetCoeff] at s
  rw [quasiFunctorClass_comp, comp_algebraMap, quasiFunctorClass_comp, comp_algebraMap,
    s, ← comp_algebraMap, ← quasiFunctorClass_comp,
    Iso.hom_inv_id, quasiFunctorClass_id, id_algebraMap]

def classicalComparison : ClassicalComparison k m where
  classic := w.classic
  actual := w.actual
  derivedAgreement := derivedAgreement_iff.mpr ⟨w.handleDiagramIso.hom, w.handleDiagramIso.isIso_hom, fun _ => rfl⟩
  map := w.compare
  order := w.order
  leg i hi l n := by
    rw [LabeledDiagram.leg, w.classic_run]
    exact collar_jetCoeff _ _ _ _ (w.leg i hi l) n
  slot_agreement := w.slotMap_eq
  sheared n x := by rw [w.slotMap_eq]; exact w.sheared n x
  horizontalFlip x := by rw [w.slotMap_eq]; exact w.horizontalFlip x
  verticalFlip := by rw [w.slotMap_eq]; exact w.verticalFlip

theorem classicalComparison_run (b) : w.classicalComparison.map.run b = w.realization b :=
  w.comparison_eq_realization b

end FilteredComparison
end BigradedTrace

end

end OAI.Geometry.ExoticSphere
