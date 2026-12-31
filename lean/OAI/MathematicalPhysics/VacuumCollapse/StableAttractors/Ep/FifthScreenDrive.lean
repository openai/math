module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusCode

/-!
# Nominal actuator drive
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Fifth

/-- Drive template for late calibration; unit real command on every drive. -/
def tplDrive [Epoch] : ℋ LowDrive :=
  fun j _ => busTpl (.inr j)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
