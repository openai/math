module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Accord.Accord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Slots

/-!
# Charge calibration at launch

See ADb4. This is for the extra component of the degree map.
We require two-sided energy control for the background and the
more precise `Accord.Responsive` on the end face of each
non-flagship mission.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Align Launch Years

variable [Request] [Design]

def atLaunch [Moment] (z : V 4 → Mat 4 4) : ChargeVec :=
  charges ((Canvas.wall 1 z).stressIn (Canvas.edge 1)) r0

variable [Scene] [Arenas] [Dial] [Fleet] [Decks]

class Point : Prop where
  energy :
    Ev (M * h ≤ |(atLaunch arena.cap).1| ∧
      |(atLaunch arena.cap).1| ≤ M * (d ^ Wave.Bb) ^ (-0.4 : ℝ))
  responsive [Voyage] : target ≠ flagship → ∀ ε : ℝ, 0 < ε →
    Ev (∃ r ≤ ε,
      Sky.Accord.Responsive r (atLaunch arena.cap) (fun k => atLaunch (launch (1, k))))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
