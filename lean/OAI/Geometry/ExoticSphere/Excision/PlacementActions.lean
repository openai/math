import OAI.Geometry.ExoticSphere.Excision.PhaseLift
import OAI.Geometry.Skein.VacuumPlacement.Realization

/-!
The chamber covering induces actions of placements on the categories and their algebras.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Excision.Phase
open Skein.EnhancedSewing

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions

def placementAction (h : PhaseMode) : Skein.VacuumPlacement.CategoryAction phaseLift.phased h :=
  Skein.VacuumPlacement.vacuumAction Chamber.reflection Chamber.chamberExtension.covered h

def algebraAction (h : PhaseMode) : Skein.VacuumPlacement.AlgebraAction phaseLift.phased h :=
  (placementAction h).algebraAction

end Excision.Phase

end

end OAI.Geometry.ExoticSphere
