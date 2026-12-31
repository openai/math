module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendPose
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPlantPrograms

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPlantSupply
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Lane.LaneAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendLetterAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.PostOffice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPrinters
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendRadiation

-- also shares the Glass installer
-- end internal

/-!
# Programmability of the senders (Send)

For every valid album there are supplier programs such that, in any
plant run with those programs and the sharp input bounds, the sender
parts of the beam remainder are precisely the requested emissions
up to high cost errors through order s. This is at the cell level,
so for example agrees with zero down every outgoing print leg. See
`SenderProgram` for the quantitative result.

This file assembles the estimates. Proof in `PostOffice`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic
open Fifth

/-- Program both senders with target α (selective emission, Send.1). -/
public theorem senderProgram :
    Usually (∀ α : ℋ Album, Album.Valid α → ∃ w, SenderProgram α w) := /-impl-/ by
  generic e =>
    have hr := demand% rims
    have hv : Send.Vault := ⟨demand% supplyKit, hr.extLFKit, fun _ => hr.work_reg (levEv 55)⟩
    have hp : Send.Post := ⟨demand% Send.glass, hv, demand% letterKit,
      demand% Send.Lane.kit, demand% printers⟩
    exact Send.programmable

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
