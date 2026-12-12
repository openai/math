import OAI.Geometry.ExoticSphere.Holonomy.MarkedLifts
import OAI.Geometry.ExoticSphere.Holonomy.SurfacePathModels
import OAI.Geometry.ExoticSphere.JetRealization.PhasedAction
import OAI.Geometry.ExoticSphere.JetRealization.PositiveModel
import OAI.RepresentationTheory.CurrentAlgebra.DualModes

/-!
We describe the span comparing a coefficient diagram with its scalar part.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh

open OAI.RepresentationTheory.Graded Holonomy
open OAI.CategoryTheory.GroupoidCoefficients AnnularWords Skein.EnhancedSewing

open OAI.RepresentationTheory.Algebraic
namespace ScalarModel

local notation "Yo" => (ReflectionContexts diskReflections)
local notation "Loc" => (SlotSystem.slots Yo)
local notation "Pal" => (JetRealization.diskMatrixLabels Yo)
local notation "P" => reflectedDisk

variable {O : CoordinateRing RepresentationTheory.CurrentAlgebra.FreeGroupOnNonzeroMatrices}

abbrev coefficientDiagram (g : RepresentationTheory.CurrentAlgebra.EquivariantCoordinates O)
    (w : ReflectionSign) :
    SplitDiagram Yo DGCat :=
  (Loc).cobarDiagram (JetRealization.phasedAction g.joint) (reflectionTwist diskReflections w) Pal

abbrev includeScalars (g : RepresentationTheory.CurrentAlgebra.EquivariantCoordinates O)
    (w : ReflectionSign) :
    (Pal).scalarDiagram ⟶ ScalarModel.coefficientDiagram g w :=
  (Pal).includeScalars ((Loc).formsAction (JetRealization.phasedAction g.joint)
      (reflectionTwist diskReflections w) False)

def ScalarComparisonSpan (p : JetRealization.PositiveModel P)
    (g : RepresentationTheory.CurrentAlgebra.EquivariantCoordinates O) (w : ReflectionSign) :
    Prop :=
  ∃ (F : ScalarModel.coefficientDiagram g w ⟶ p.relabeled), includeScalars g w ≫ F =
    p.scalarInclusion ∧
    ∀ i j, Morita.ConeBound 2 (Morita.CohomologyMap.ofMap ((F.app (P).one).map i j))

def AdmitsScalarComparison : Prop :=
  ∀ p : JetRealization.PositiveModel P,
    ∃ (O : CoordinateRing RepresentationTheory.CurrentAlgebra.FreeGroupOnNonzeroMatrices)
    (g : RepresentationTheory.CurrentAlgebra.EquivariantCoordinates O) (w : ReflectionSign),
    ScalarComparisonSpan p g w

end ScalarModel

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere
