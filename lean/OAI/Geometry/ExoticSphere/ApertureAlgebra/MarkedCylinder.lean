import OAI.CategoryTheory.BigradedDG.ConeMap
import OAI.Geometry.ExoticSphere.CylinderAction
import OAI.Geometry.ExoticSphere.MarkedTube

/-!
In the height slab, the class of the marked cylinder equals the torus factor placed at any interior
level.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
open scoped Cap _root_.Manifold ContDiff _root_.Topology Function
open OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG Skein.SeparatingCut
  ParallelCore
open Cap WesternCollar
open Skein.ChartIsotopy Width OAI.CategoryTheory.BigradedDG.TensorCategory
open OAI.CategoryTheory.BigradedDG.GradedRetract
open OAI.CategoryTheory.BigradedDG.EndAlgebra Width.SeamCharge

open Skein.AnnularTrace ApertureAlgebra Lattice.West
open CylinderOperators
namespace ApertureAlgebra.MarkedCylinder

private abbrev tube := WesternCollar.MarkedTube.tube

variable {H : BallOperations} (e : Reparametrization.PreservesIdentity H)

private abbrev ambient := cut SlotSlope.orientation e

abbrev filling :=
  (Tube.Filling.closedPair_framed (S := MarkedCylinder.ambient e) MarkedCylinder.tube).action
    (WesternCollar.MarkedTube.betweenCuts SlotSlope.orientation e)

/-- Insertion at an interior level recovers the phased cylinder class. -/
theorem cls_eq_torusFactor (r : ↥levels) (h : r.val ∈ Set.Ioo InsetTube.band.lo InsetTube.band.hi) :
    (filling e).cls = ((SeamTori.TorusFactor.slot 10).filling h SlotSlope.orientation e).cls := by
  have resize := FramedTube.ParallelTori.cls_eq_of_isotopy
    (Tube.Filling.closedPair_framed (S := MarkedCylinder.ambient e) MarkedCylinder.tube) (Tube.Filling.closedPair_framed (S := MarkedCylinder.ambient e) InsetTube.markedTube)
    (WesternCollar.MarkedTube.betweenCuts SlotSlope.orientation e) (InsetTube.betweenCuts_marked SlotSlope.orientation e)
    (MarkedTube.exists_isotopy_to_inset SlotSlope.orientation e)
  exact resize.trans (SlotComparison.markedCylinder_eq_insertion e r h)

end ApertureAlgebra.MarkedCylinder

end

end OAI.Geometry.ExoticSphere
