import OAI.CategoryTheory.DG.NaturalityOfTransposition
import OAI.Geometry.ExoticSphere.Excision.ExactCuts
import OAI.Geometry.Skein.BoundaryAction.SplitFillings
import OAI.Geometry.Skein.PairingEvaluation
import OAI.Geometry.Skein.SeamAction.Insertion
import OAI.Geometry.Skein.SeamNormalization.SeparatingSeams
import OAI.Geometry.Skein.SewingCompatibility

/-!
Reflection and duality give pair evaluations compatible with sewing chambers along a seam.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Excision.Pasting

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions

def reflectionAndRigidity :
    Skein.BoundaryAction.GenerationLaws Skein.Khovanov.SignedOperations.ballOperations
      Skein.SeamAction.gluingSystem :=
  Skein.BoundaryAction.generate Skein.SignedDisk.Cylinder.labels_compatible.refl
    Skein.SeamAction.gluingSystem_rigid
    (fun h => Skein.SeamNormalization.resolution
        (Skein.SignedDisk.Cylinder.movieRealization.skeinPresentation h))

end Excision.Pasting

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision
open Skein.Collar Skein.SpatialAlgebra Skein.SeamAction Skein.EnhancedSewing

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions

namespace Pasting

def reflectionModel {S : PhasePair} {R : S.Reflection} (M : EquivariantModel R) (h : PhaseMode) :
    ReflectionData R (M.classDiagram h) where
  reflection := M.reflectionE h
  modelComparison := M.comparisonSpan h
  reversalData := {
    reflectFiber := M.reflectClosed
    closedExpression := by intros; rfl
    raw := M.reflectClosed_raw
    toClasses := M.reflectClosed_reflection
  }

private theorem exists_pairEvaluation (h : PhaseMode) :
    ∃ q : (Skein.PairingDescent.comparisonDiagram (Chamber.enhancedModel.reflectionE
          h)).DescendedAction Skein.MirrorComparison.comparisonProvider.pairingDiagram,
      Skein.PairingDescent.EvaluatesAllPairs (Chamber.enhancedModel.reflectionE h) q
        (Seam.movieAction h) :=
  Chamber.enhancedModel.exists_pairingEvaluation Skein.MirrorComparison.comparisonProvider
    Chamber.cylinderEvaluation Cylinder.movieEvaluation Seam.evaluation_trace
    (fun _ => rfl) h (BandAdjunction.singletonDescent h) (Seam.has_reflectedAdjoints h)

def dualityModel (h : PhaseMode) :
    ActionAndDuality (Chamber.enhancedModel.classDiagram h)
      Skein.MirrorComparison.comparisonProvider.pairingDiagram where
  cups := Skein.MirrorComparison.comparisonProvider.cups
  satisfiesExcision := Seam.rigidSegal h
  compatible := Chamber.enhancedModel.segalCof_classes h
  reflection := Chamber.enhancedModel.reflectionE h
  inducedMap := (exists_pairEvaluation h).choose

theorem evaluatesAllPairs (h : PhaseMode) :
    Skein.PairingDescent.EvaluatesAllPairs (dualityModel h).reflection (dualityModel h).inducedMap
      (Seam.movieAction h) :=
  (exists_pairEvaluation h).choose_spec

def sewingModel : SewingOperations Chamber.reflection where
  diagram := Chamber.enhancedModel.classDiagram
  sewingAction h := (dualityModel h).sewingAction (reflectionModel Chamber.enhancedModel h) rfl

theorem sewing_compatibility (h : PhaseMode) :
    (sewingModel.sewingAction h).AttachmentCompatible Cylinder.movieEvaluation :=
  Attachments.attachmentCompatible (edgeAttachments (Chamber.enhancedModel.classDiagram h))
    (l := reflectionModel Chamber.enhancedModel h) (g := dualityModel h)
    (T := Seam.movieAction h) (pr := Cylinder.movieEvaluation) rfl
    (edgeAttachments_respectsAttachment (dualityModel h) (reflectionModel Chamber.enhancedModel h)
        (Seam.movieAction h)
      Skein.MirrorComparison.comparisonProvider.compatibleCupAction (evaluatesAllPairs h))
    (Seam.has_reflectedAdjoints h)
    (MovieEvaluation.hasSeamEvaluation (Skein.SignedDisk.Cylinder.movieRealization.skeinPresentation
          h) (Seam.movieAction h))
    (fun _ _ _ => rfl)

end Pasting

def chamberSewing : Sewing phaseLift.phased :=
  Pasting.sewingModel.sewing

end Excision

end

end OAI.Geometry.ExoticSphere
