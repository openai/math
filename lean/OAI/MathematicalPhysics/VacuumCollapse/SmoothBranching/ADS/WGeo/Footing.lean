module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger

/-!
# Compact energy and angular tests

Contract for oscillator moments at a regular pump (reflecting proof,
ADS §§H–J). From first moments we get a strict energy-angular gap.
Second moments yield nondegeneracy for all four compact generators.
And third moment lower bounds will give a substantial curvature charge
at the focus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Pack

variable [Request] [Design] [Block]

structure Deep (y : WallOsc) : Prop where
  low : Low (c 99) (kip2 y (wEnergy y)).re
  price : Price (-c 99) (kip2 y (wEnergy y)).re
  cube : Low (-2 * Bb + c 99) (kip2 y (wEnergy (wEnergy (wEnergy y)))).re
  tiny (w) : Price 0 w → Price (c 105) (kip2 y (wAng w y)).re
  faithful (t : K) (w) : ExactPrice 0 (t,w) → Low (c 130) (knorm2 (t • wEnergy y + wAng w y))

class Footing [Loom] [Loft] [Vapor] [Cleared] : Prop where
  deep (θ) : Deep (Cleared.x.boat.wave θ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
