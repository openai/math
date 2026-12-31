module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitSyntax
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendWind

-- internal

/-!
# Layout of both printing senders

Hardware builder for Send.1–3. Validity in `Fifth.Send.Pass`.
No dependence on placement nor tuning.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

def senderLayout [Epoch] : ℋ Fifth.Layout := /-impl-/
  senderBuild

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
