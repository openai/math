module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry.Anchor

-- internal

/-!
# The scalar detector (Foundry.1)

A smooth test tensor having unit pairing with the Eulerian metric
response to scaling the station's own message. Chosen also to apply
after remote moment corrections.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

/-- Activation sensor for message scaling; see `Specs`. -/
def ampSensor [Epoch] : ER.TenF := /-impl-/
  Foundry.anchor.sensor

theorem early_ampSensor : Early 40000001 ampSensor := /-impl-/
  Foundry.early_anchor.map (fun a => a.2.sensor)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
