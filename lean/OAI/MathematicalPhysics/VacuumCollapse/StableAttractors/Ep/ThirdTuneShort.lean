module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledSeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Front

/-!
# Anticipated optical Jacobian

Apply the short-leg label formula to the ideal kit. This reference
is based at the seat (before repainting).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
@[expose] public section
noncomputable section

variable [Epoch]

/-- Anticipated label Jacobian at printing, in Eulerian space. -/
def seatJac [Cur] (p : Port) (late : Bool) : Mat 3 4 :=
  let s := seat p.gate
  let L := optic.label p
  Tune.printJac stationI gateTime (s.center L) (printTime late) (s.proj L)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
