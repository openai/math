module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate.APIScreenRead
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Deck

/-!
# Physical launch calibration

Following ADS Y. Relates the angular readings to the original
launch density on a common screen. This comparison only requires
the scales controlling the launch geometry, not a power of `N`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Years Action Launch Align

variable [Request] [Design] [Scene] [Dial] [Fleet] [Decks] [Arenas] [Strip.Seed] [Stage]

class Calibration : Prop where
  close [Voyage] [Shot] (hc : Ev (control ∈ controlSet)) :
    Ev (∀ t ∈ Set.Icc (Strip.time 1) (Strip.time 2), ∀ n : V 3, rad n = 1 →
      let f := launchDensity (launch control) arena.fill t n
      |rho t n - bias / 4 * f| ≤ Real.sqrt r0 * (1 + f))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate
