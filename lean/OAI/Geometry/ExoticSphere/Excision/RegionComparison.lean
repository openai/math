import OAI.Geometry.ExoticSphere.EasternComparison.EasternTransposition
import OAI.Geometry.ExoticSphere.Excision.ChamberSewing

/-!
Region comparison specializes the sewing model to the chosen chamber evaluation.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.Pasting

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions

def regionComparison :
    EasternComparison.RegionComparison Chamber.reflection
      (Chamber.enhancedModel.classDiagram .lifted) where
  realization := Skein.MirrorComparison.comparisonProvider.pairingDiagram
  readerComparison := dualityModel .lifted
  regionData := reflectionModel Chamber.enhancedModel .lifted
  sameEvaluation := rfl

end Excision.Pasting

end

end OAI.Geometry.ExoticSphere
