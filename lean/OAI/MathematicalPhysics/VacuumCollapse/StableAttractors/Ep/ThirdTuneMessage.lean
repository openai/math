module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryReadMail

/-!
# Adjusted profile

Slow program including curvature controls as in Thread.3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

/-- The slow program associated to each knob choice:
add the perturbation encoded by the knob's gate reading component. -/
@[expose] public noncomputable def msgOn [Epoch] [Cur] (k : Knob) : Source.Profile :=
  station.profile + readGain • readMail k.2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
