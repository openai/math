module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIReflection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Light

/-!
# Parity calibration of smooth strip defects

After subtracting the force of the auxiliary metric, the smooth defects to
leading order are a flare of an inversion-even phase. This statement does
not concern parity of the sharper, conormal pulse component.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Years
open scoped FastInstances FastInstances.Normed

open Set Soft.Geo
open scoped ContDiff Topology

variable [Request] [Design] [Scene] [Dial] [Launch.Motives]

/-- Bounds for the flares of auxiliary metrics on the physical half. -/
class Pilot : Prop where
  smooth : Ev (∀ a, ∀ p ∈ ESU.half, ∀ᶠ q in 𝓝 p, CmAt ESU ∞ (flare (linLight a)) q)
  price (a : Hy Launch.Axle) : Tube univ strap ‖a‖ (flare (linLight a))

variable [Fleet] [Seed] [Stage]

class Parity : Prop where
  split [Voyage] {w : Hy Control} (hw : Ev (w ∈ controlSet)) :
    ∃ g : Hy (ESU → Phase),
      Ev ((∀ p ∈ ESU.half, ∀ᶠ q in 𝓝 p, CmAt ESU ∞ (flare g) q) ∧
        pullPhase .inversion g = g) ∧
      Tube univ strap
        (m + M ^ (0.05 : ℝ) * ‖Launch.amp w‖)
        (sm w - flare (linLight (Launch.amp w)) - flare g)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip
