module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClosePlant
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendPose
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendRaster
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendTransmit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendRadiation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBusTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PlantOps.Audio.FifthPlantInterference

-- internal

/-!
# The programmed plant

Main plant theorem. Putting the two programs together, applying the
beam reduction, and accounting also for strong interference, yields
the plant specification to be used to close the loop.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic
open Fifth

/-- Build a programmed machine from an album (printer payloads) and a
reserved reply (bus memory program). -/
theorem machine_exists : Usually (
    ∀ α : ℋ Album, Album.Valid α →
    ∀ R : ℋ Bus.Reply, Bus.Valid R → Reserved R →
    ∃ M : ℋ Machine, Machine.Programmed M (raster α) R) := /-impl-/ by
  generic e =>
    have n : PlantOps.Noising := demand% PlantOps.Audio.interference
    intro α ha R hr h
    exact (demand% PlantOps.assemble) n (demand% rasterKit) α R ha
      ((demand% senderProgram) α ha) ((demand% busProgram) R hr h)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
