import OAI.Geometry.ExoticSphere.Excision.EmbeddingSquares
import OAI.Geometry.ExoticSphere.Excision.PlacementActions
import OAI.Geometry.ExoticSphere.Excision.SeamBalance

/-!
Compose base change squares for iterated cuts and for cuts with separated overlap.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores
open Skein.EnhancedSewing

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions

theorem iterated_overlap_base_change (h : PhaseMode) :
    Excision.ChamberOverlap.OverlapLaws Excision.phaseLift.phased h :=
  Excision.ChamberOverlap.overlapLaws Excision.Chamber.reflection
    (Excision.Chamber.enhancedModel.comparisonSpan h) (Excision.Seam.erasureExcision h)
    Excision.Chamber.chamberExtension.covered (Excision.Phase.placementAction h)

theorem separated_overlap_base_change (h : PhaseMode) :
    Excision.ChamberOverlap.FlankingBC Excision.phaseLift.phased h :=
  Excision.ChamberOverlap.flankingBC Excision.Chamber.reflection
    (Excision.Chamber.enhancedModel.comparisonSpan h) (Excision.Seam.erasureExcision h)
    Excision.Chamber.chamberExtension.covered (Excision.Phase.placementAction h)

end Annulus.ParallelCores

end

end OAI.Geometry.ExoticSphere
