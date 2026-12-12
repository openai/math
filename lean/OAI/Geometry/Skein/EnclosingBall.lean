import OAI.Geometry.ExoticSphere.CapEvaluation
import OAI.Geometry.Skein.SectorPlacement

/-!
An enclosing ball contains the moved sector, its chart ball and the disjoint torus ports.
-/

namespace OAI.Geometry.Skein

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix DirectSum
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

namespace SectorPlacement.PairMotion
open NormalFraming OAI.Topology.AlexanderSpanier TubePlacement TubeSlices TubeSlices.DiskCenters
  RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.FrameField CoreLoop SectorModel.TorusFilling DiskReading
  BallSplitting
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Meridian Sector.Meridian.Arc
  Sector.Meridian.Transport Sector.Meridian.Transport.Bidegree
open scoped Sector.Meridian Sector.Meridian.Arc
open BallPattern SectorModel.ProductSurface TubePlacement.ParallelTori TubePlacement.AdaptedCharts
  CoreLoop.ClosedEvaluation
local notation "U"=> _root_.OAI.Geometry.Skein.Sector.Meridian.Arc
variable {S : SeparatingCut.Ambient} {T : FramedTube S.X} {Q P : Region S} {t r : ℝ} {u : U}

open Sector.Region.Filling

structure EnclosingBall (M : Placement T u t r) where
 port : EmbeddedBall S.orientation
 sector_subset : (M.fiberMotion.move.f '' (EmptySector.region T u).carrier) ⊆ port.inside
 chartBall_subset : (M.chart.ball 0).body ⊆ port.inside
 ports_subset i : (M.port i).body ⊆ port.inside

end SectorPlacement.PairMotion

end

end OAI.Geometry.Skein
