import OAI.Geometry.ExoticSphere.Excision.PhaseLift
import OAI.Geometry.Skein.SpatialAlgebra.GlobalDiagram

/-!
Cylinder movies act on the chamber theory compatibly with reflection.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Excision
open Skein.EnhancedSewing

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local irreducible] Chamber.chamberExtension

theorem Cylinder.reflection_compatibility : Skein.BallGerm.ReparamRefl
    Skein.Khovanov.SignedOperations.ballOperations :=
  Skein.SignedDisk.Cylinder.labels_compatible.refl

def cylinderAction : GeometricRepresentation chamberTheory phaseLift :=
  Chamber.chamberExtension.diagramAll Cylinder.reflection_compatibility Phase.orbitAndCompression

def Cylinder.movieEvaluation :
    Skein.CylinderMovie.GradedEvaluation cylinderAction.eval_phasedFilm :=
  Chamber.cylinderEvaluation.gradedEvaluation Cylinder.reflection_compatibility

end Excision

end

end OAI.Geometry.ExoticSphere
