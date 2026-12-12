import OAI.Geometry.ExoticSphere.Detection.SewnEvaluation
import OAI.Geometry.ExoticSphere.Excision.ChamberSewing
import OAI.Geometry.ExoticSphere.Excision.PastingLaw
import OAI.Geometry.Skein.InsertionAndSplicing

/-!
The product and pasting laws supply compatible evaluations on sewn pieces.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local irreducible] Chamber.chamberExtension

def productEvaluation :
    Skein.EnhancedSewing.PrismLaw cylinderAction.eval_phasedFilm chamberSewing :=
  @Skein.PrismEvaluation.prismLaw _ _ _ _ _ Cylinder.movieEvaluation chamberSewing
    Pasting.reflectionAndRigidity
    (fun s h => (@Pasting.sewing_compatibility h).activation s)

end Excision

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local irreducible] Chamber.chamberExtension Pasting.sewingModel

def pastingEvaluation :
    Skein.EnhancedSewing.SewingLaw cylinderAction.eval_phasedFilm chamberSewing :=
  SeamIsotopy.pasteLaw Cylinder.movieEvaluation chamberSewing Pasting.reflectionAndRigidity
    (fun _ s h A B =>
      (@Pasting.sewing_compatibility h).hinge (SeamIsotopy.round s).toCutTriple A B)

end Excision

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Excision

abbrev sewingEvaluations : Detection.SewnEvaluation cylinderAction.eval_phasedFilm :=
  ⟨chamberSewing, @productEvaluation, pastingEvaluation⟩

end Excision

end

end OAI.Geometry.ExoticSphere
