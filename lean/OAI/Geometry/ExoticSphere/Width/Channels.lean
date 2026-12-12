import OAI.Geometry.ExoticSphere.Annulus.TorusCharts
import OAI.Geometry.ExoticSphere.Decomposition.SeparatorCoordinates
import OAI.Geometry.ExoticSphere.Excision.BandAdjunctions
import OAI.Geometry.Skein.ThroughStrand.SlotCoordinates

/-!
Extend the torus charts through both joints to obtain a channel in each slot window.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Width.Channels
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition CollarSlots AnnularWords Skein.EnhancedSewing Skein.ThroughStrand
  Skein.ThroughStrand.Slot Sweep Decomposition.Seams

variable {K : Skein.BallOperations} {l : Detection.TraceMovies K (s := heightSplitting.positiveBoundary) emptyTangle} {M : Models}
variable (w : Detection.SlotWindows M decomposition l)

def chartCover : Coordinates decomposition (fun _ => true) w.window where
  post := SeparatorCoordinates.coordinates
  chart := SeparatorCoordinates.chart
  coords s z t h := SeparatorCoordinates.chart_coordinates s z t (zone_full h)
  pos s z t h := SeparatorCoordinates.chart_pos s z t (zone_full h)
  chart_eq s z t := SeparatorCoordinates.coordinates_inj <|
    (SeparatorCoordinates.chart_coordinates _ _ _ (slot_aperture true s t.prop)).trans
      (((congrArg SeparatorCoordinates.coordinates (w.placement_eq s z t)).trans (SeparatorCoordinates.coordinates_slotPoint ..)).symm)
  escape _ e := by cases e

theorem channels_of_charts {Q : PhasedCategories} (b : CylinderOps)
    {A : Skein.CylinderMovie.CylinderAlgebra .lifted} (m : PhasedComparison Q A) :
    WidthReduction Q b w.window :=
  (chartCover w).disjointExpansions.channels b (isotopyInvariant m)

end Width.Channels

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option backward.isDefEq.respectTransparency false

namespace Width

theorem torus_chart_channels :
    ∀ M, Sweep.WidthReduction Excision.phaseLift.phased Excision.bandAdjunctions.cylinderOps
      (Annulus.TorusCharts.charts M).window :=
  fun M => Channels.channels_of_charts (Annulus.TorusCharts.charts M)
    Excision.bandAdjunctions.cylinderOps (Excision.Chamber.reflection.cylinderRealization .lifted)

end Width

end OAI.Geometry.ExoticSphere
