import OAI.Geometry.ExoticSphere.CapEvaluation
import OAI.Geometry.ExoticSphere.SlotComparison

/-!
A pair of sector readings of total degree zero gives both a cap class and a label on the rim of an
evaluation ball.
-/

/-! ## Monomial expansion of the scored subspace at the level of both sectors -/

namespace OAI.Geometry.ExoticSphere

open scoped BigOperators DirectSum ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter _root_.Topology LinearMap
noncomputable section
namespace MarkedSectors
open Skein Skein.SeparatingCut ParallelCore Skein.Sector
open Skein.Sector.Region Skein.Sector.Meridian Skein.Sector.Meridian.Arc
  Skein.Sector.Meridian.Transport Skein.Sector.Meridian.Transport.Bidegree
open CapEvaluation CapEvaluation.DegreeZero
open Skein.CoreLoop Skein.CoreLoop.ClosedEvaluation Skein.CoreLoop.ClosedEvaluation.PairEnclosure
open SectorClosure (pairedProfile semicircle)
open Skein.Isotopy (BallBoundary)
variable {S : Ambient} {T : FramedTube S.X}
    {J : Band} {w : closedRegion T Tube.tubeRadius ⊆ S.gap J.lo J.hi}
    {P : PhasedBoundaryLink Tube.tubeRadius}

/-- An index for geometric marked opening columns. -/
structure PairedProfileReading (T : FramedTube S.X) where
  complementReading : SectorDrawing (S := S) T pairedProfile semicircle.complement
  semicircleReading : SectorDrawing T pairedProfile semicircle
  localization : PairEnclosure.LocalizedPair (T := T) (K := sectorWall T) complementReading semicircleReading
  degree_zero : totalDegree T complementReading semicircleReading = 0

namespace PairedProfileReading
variable (B : EvaluationBall T J w pairedProfile) (r : CapModule T →ₗ[ℂ] ℂ × ℂ)
  (e : PairedProfileReading T)

abbrev cap : CapModule T :=
  composeSectors T pairedProfile e.complementReading.cls e.semicircleReading.cls

def ballLabel : Label B := evaluate e.complementReading e.semicircleReading B e.localization

end PairedProfileReading

end MarkedSectors

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Real DirectSum
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section
namespace MarkedSectors
open Skein Skein.SeparatingCut Skein.CoreLoop Skein.CoreLoop.ClosedEvaluation
open ParallelCore Skein.Sector Skein.Sector.Region Skein.Sector.Meridian
  Skein.Sector.Meridian.Transport Skein.Sector.Meridian.Transport.Bidegree Skein.Sector.Meridian.Arc
open scoped Skein.Sector.Meridian Skein.Sector.Meridian.Arc
open CapEvaluation CapEvaluation.DegreeZero
open SectorClosure (pairedProfile semicircle)
open Skein.Tube.Filling

set_option maxRecDepth 6000
variable {S : Ambient} {T : FramedTube S.X}

local notation "▽" => SectorClosure.Degree.sectorAroundPi

-- Two strict placements.
variable {J : Band} {w : closedRegion T Tube.tubeRadius ⊆ S.gap J.lo J.hi}

structure ExpandedArc (B : EvaluationBall T J w pairedProfile) extends Arc where
  semicircle_lo_lt : semicircle.lo < toArc.lo
  lo_lt_sector : toArc.lo < (▽).lo
  sector_hi_lt : (▽).hi < toArc.hi
  hi_lt_period : toArc.hi < semicircle.complement.hi
  mapsTo_ball : MapsTo B.motion.f (toArc.closedSector T Tube.tubeRadius) B.ball.inside

end MarkedSectors

end

end OAI.Geometry.ExoticSphere
