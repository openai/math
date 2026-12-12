import OAI.Geometry.ExoticSphere.ClosedSkein
import OAI.Geometry.Skein.SectorPlacement

/-!
The marked aperture supplies the tube and finite-dimensional label spaces for transporting the
parallel pair.
-/

namespace OAI.Geometry.ExoticSphere

-- Lower & upper bounds at the common site. Actual equations.
open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix DirectSum Cap
open Skein Skein.SeparatingCut Skein.SeparatingCut.Straightening
noncomputable section
namespace Aperture.PairTransport
open Skein.NormalFraming Skein.TubePlacement Skein.TubeSlices Skein.RimStraightening
  Skein.SectorModel Skein.SectorModel.DiskPairs
open Skein.RadialCoordinates Skein.SeparatingCut.FrameField Skein.CoreLoop Skein.DiskReading
  Skein.BallSplitting
open ParallelCore Skein.Sector Skein.Sector.Region Skein.Sector.Meridian Skein.Sector.Meridian.Arc
  Skein.Sector.Meridian.Transport Skein.Sector.Meridian.Transport.Bidegree
open scoped Skein.Sector.Meridian Skein.Sector.Meridian.Arc
open Skein.BallPattern Skein.SectorPlacement Skein.SectorPlacement.ComplementaryArc
  Skein.Sector.Region.Filling Skein.DiskChart Skein.SectorPlacement.PairMotion
  Skein.CoreLoop.ClosedEvaluation Cap CapEvaluation CapEvaluation.DegreeZero
open SectorClosure (pairedProfile semicircle)
open ApertureAlgebra Skein.AnnularTrace WesternCollar
open ClosedSkein Skein.FramedTube ApertureAlgebra

abbrev tube := SlotFraming.Shear.tube 8 SlotChart.End.target

abbrev axis : Meridian.Transport.AxisChart :=
  Tube.LabelData.adaptedArc (S := region) PairTransport.tube
local notation "w"=> Tube.tubeRadius_lt_one
abbrev ballData : Tube.LabelData.Data region.ballData :=
  Aperture.PairEvaluation.ballData Khovanov.SignedOperations.movieData

abbrev tubeMove := MarkedTube.coreReversal (preservesIdentity Khovanov.SignedOperations.operations)

open Skein.SectorGluing SlotFraming.Incidence

open ClosedSkein CapEvaluation CapEvaluation.DegreeZero

variable {t r α : ℝ}

variable (P : ComplementaryArc.Placement (S := region) PairTransport.tube semicircle Tube.tubeRadius
    w Tube.outerRadius_lt_tubeRadius α t)

instance finiteDimensional_labels (L : FramedLink) (j : Skein.Bidegree) :
    FiniteDimensional ℂ (region.ballData.Label L j) := by
 let : FiniteDimensional ℂ (Fiber region.ballData L) := ballData.ranks.finite L
 exact Module.Finite.of_injective (includeLabel region.ballData L j)
   (Function.LeftInverse.injective (g := DirectSum.component ℂ Skein.Bidegree _ _)
     (fun _ => DirectSum.component.lof_self ..))

end Aperture.PairTransport

end

end OAI.Geometry.ExoticSphere
