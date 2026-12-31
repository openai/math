module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Lane.Lane
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPrinters -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFinalKit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneInterface -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendLetterAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPlantSupply -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Lane.LaneExec -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendAfterglow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPricing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Theorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistGateProof -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI

-- internal

/-!
# Single-lane laws

Generic assembly; proof in `LaneTree` and `LaneExec`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Lane

set_option autoImplicit false

open scoped Tactic.Generic

open Ep in
/-- Single-lane estimates and programming of the corresponding hardware. -/
public theorem kit : Usually Kit := /-impl-/ by
  generic ep =>
    have : BeamOK := demand% beamOK
    have : GateInterfaces := demand% gateInterfaces
    have : FinalKit := demand% finalKit
    have : LetterKit := demand% letterKit
    have : Printers := demand% printers
    have : Afterglow := demand% afterglow
    have : PriceCells := demand% priceCells
    have : ExportPricing := demand% exportPricing
    have : SupplyKit := demand% supplyKit
    have : Ready := ⟨demand% gateTwist, demand% Token.active, Cell.view_reg⟩
    exact solved

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Lane
