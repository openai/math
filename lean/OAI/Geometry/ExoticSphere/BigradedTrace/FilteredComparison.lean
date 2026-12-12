import OAI.CategoryTheory.FilteredDG.MarkedComparisonDiagram
import OAI.Geometry.ExoticSphere.BigradedTrace.AnnulusTurns
import OAI.Geometry.ExoticSphere.BigradedTrace.LayerChart

/-!
The filtered surface diagrams are compared with the algebra diagrams for the ordinary and generic
collar actions.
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

abbrev comparisonToVacuum (m : AnnularComparison a j pin) :=
  quasiFunctorClass m.comparison ≫ₜ j.compareVacuum.algebraClass

structure FilteredComparison (k : GenericLocalization F) (m : AnnularComparison a j pin) where
  ribbon : ComparisonDiagram (TermContext HandleColors) Unit
  segal1 : ribbon.first.Segal
  segal2 : ribbon.second.Segal
  handleDiagramIso : Ho.of ribbon.totalAlgebra ≅ Ho.of k.raw.restrictHandles.diagram

  layerChart (b : HandleColors) : LayerChart a (shape b) (ribbon.secondGraded.obj ctx⟦b⟧)
  order (i : Incidence.Seam) (hi : i.val < 6) : Decomposition.IncidentSlots i ≃ Legs .pants
  leg (i hi l) : (layerChart .band).CollarCompatibility (layerChart (.vertex i hi)) (order i hi l)
    (ho (ribbon.secondGraded.map (leg_active _ _ i hi l)))

  slot_agreement :
    quasiFunctorClass ((layerChart .band).base.hom ≫ (ribbon.evaluate ctx⟦.band⟧).algebraComparison ≫
      SplitDiagram.derivedEval ctx⟦.band⟧ handleDiagramIso.hom ≫ k.raw.restrictHandles.label .band) =
    comparisonToVacuum m

  sheared (n x) :
    (quasiFunctorClass (k.raw.turn (shear n))).algebraMap ((comparisonToVacuum m).algebraMap x) =
      (comparisonToVacuum m).algebraMap x
  horizontalFlip (x) :
    (quasiFunctorClass (k.raw.turn (AxisComparison.secondReflection 0))).algebraMap ((comparisonToVacuum m).algebraMap x) =
      (comparisonToVacuum m).algebraMap (c.rev.ring x)
  verticalFlip : ∃ z, ∀ x,
    (quasiFunctorClass (k.raw.turn (AxisComparison.firstReflection 0))).algebraMap ((comparisonToVacuum m).algebraMap x) =
      (comparisonToVacuum m).algebraMap ((c.scaling z).ring x)

namespace FilteredComparison
variable (w : FilteredComparison k m)

abbrev run (b : HandleColors) : ComparisonData Unit := w.ribbon.evaluate ctx⟦b⟧

abbrev realization (b : HandleColors) :
    DerivedHom (c.algebra (shape b)) (rawTargets F (HandleColors.includeColor b)) :=
  (w.layerChart b).base.hom ≫ (w.run b).algebraComparison ≫
    SplitDiagram.derivedEval ctx⟦b⟧ w.handleDiagramIso.hom ≫ k.raw.restrictHandles.label b

end FilteredComparison
end BigradedTrace

end

end OAI.Geometry.ExoticSphere
