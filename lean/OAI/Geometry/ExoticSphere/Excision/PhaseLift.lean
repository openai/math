import OAI.Geometry.ExoticSphere.Excision.ChamberTheory
import OAI.Geometry.Skein.SpatialAlgebra.Compression
import OAI.Geometry.Skein.SpatialAlgebra.PhaseDecomposition

/-!
Orbit and compression data give a phase lift for the chamber theory.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Excision
open Skein.EnhancedSewing

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions

namespace Phase

theorem liftDecomposition : Chamber.chamberPair.PhaseDecomposition :=
  Chamber.chamberExtension.diskGenerated.phaseDecomposition

theorem orbitAndCompression : Chamber.reflection.GaugeDecomposition :=
  liftDecomposition.gaugeDecomposition _

end Phase

def phaseLift : PhaseLift chamberTheory.categories :=
  Chamber.reflection.reflectionData Phase.orbitAndCompression

end Excision

end

end OAI.Geometry.ExoticSphere
