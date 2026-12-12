import OAI.Geometry.Skein.AuxiliaryTorus
import OAI.Geometry.Skein.Unlabelled

/-!
Extending the unlabelled tube filling by the empty exterior gives the framed product torus.
-/

namespace OAI.Geometry.Skein.Unlabelled

open scoped ContDiff _root_.Topology _root_.Manifold Function Real DirectSum
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

open Skein SeparatingCut CoreLoop BallSplitting
open ExoticSphere.ParallelCore Sector Sector.Region
open Sector.Meridian Sector.Meridian.Arc Sector.Meridian.Transport
  Sector.Meridian.Transport.Bidegree
open Tube.AuxiliaryTorus EulerShift Retiming Tube.Filling
namespace ProductTorus
variable {S : Ambient} (T : FramedTube S.X) {R : ℝ} (p : OppositeFramings.outRadius < R) (h : R < 1)

def filling : Unlabelled.Filling (CoreLoop.ClosedEvaluation.fullSlice S).piece :=
  Unlabelled.extendByEmpty (⟨sewnOval T p h, rfl⟩ : Unlabelled.Filling _)

lemma sheet_filling : (filling T p h).val.sheet = productTorus T p := by
  apply FramedSubmanifold.ext_frame; funext x
  change (Tube.Filling.extendByEmpty (sewnOval T p h)).frame x = _
  by_cases i : x ∈ closedRegion T R
  · exact (extendByEmpty_on _ i).self_of_nhds.trans (frame_sewnOval T p h i).self_of_nhds
  have k := mt (fun t => openRegion_subset T R t) i
  exact (extendByEmpty_off _ k).self_of_nhds.trans (frame_eventually_zero T p h k).self_of_nhds.symm

end ProductTorus

end

end OAI.Geometry.Skein.Unlabelled
