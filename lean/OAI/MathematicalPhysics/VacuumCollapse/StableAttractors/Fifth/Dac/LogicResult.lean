module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Hardware
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.LogicMake -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicLink -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicColumns -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistBareProof -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# DAC open-loop hardware theorem

Instantiating the blueprints: the static plan has open-cut
semantics as needed by DAC (after installation, with master
witness for its pumps). See `Columns` for assembly.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac

set_option autoImplicit false

open scoped Tactic.Generic

theorem hardware : Usually HasHardware := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Blue.Shop := {
      toKit := demand% Relay.kit
      toFitsGrating := demand% Blue.fitsGrating
      bare := demand% Ep.bareTwist
    }
    exact ⟨Blue.bonus, Blue.bonus_pos,
      fun r m => (Blue.UnitPlan.mk r m).box,
      fun r m h => (show Blue.UnitPlan.Mounted ⟨r, m⟩ from h).hardware⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac
