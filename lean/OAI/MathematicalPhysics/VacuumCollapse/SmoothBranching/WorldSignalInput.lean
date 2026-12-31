module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Closed.RepairClosed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.PinData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterAPI

/-!
# Finite-window signals: chamber-stage interface

See `World.Signal`. In both cases we're asking for seam-crossing
signals to designated targets at the station, with the actual chamber cones shadowing
on deep seam windows for each late launch (`Beacon`).
In passage C we also ask for pin-to-stop signals and shadowing *uniform* over seams
as launches get later (`Stops`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section

open Set Filter World Chambers

namespace Closed

open Helpers

/-- Signal from the emitter to the whole horizon seam at station. -/
class Beacons [Chambers] [EmitterStart] [Helpers] : Prop where
  beacon : ∀ᶠ n in atTop, Beacon (gi n) (ge n) period EmitterStart.x
    ((fun x => model.r.r (0, x) • x) '' {x | rad x = 1})

end Closed

namespace Crease

open PinData

/-- Signal from the emitter to the pin; and from pin to stop. -/
class Beacons [Chambers] [EmitterStart] [PinData] : Prop where
  beacon : ∀ᶠ n in atTop, Beacon (gi n) (ge n) period EmitterStart.x {pin}
  stops : Stops ge period pin

end Crease

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
