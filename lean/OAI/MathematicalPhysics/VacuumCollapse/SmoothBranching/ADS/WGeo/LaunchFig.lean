module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Lamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Yard

/-!
# The launch curvature signal

The prediction of compact Weyl curvature from the amplitude, near time zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Wave Wave.WStable
open scoped Real

variable [Request] [Design] [SecMetric]

/-- Launch signal as a Weyl tensor, in compact disk coordinates.
We take the real part of the amplitude. -/
def launchFig [Moment] (q : Tune) (x : V 4) : T4 4 :=
  deriv (fun ε : ℝ => Coord.weyl (bg + ε • castHue 1 (xray q)) x) 0

class LaunchFig [Scene] [Signal] [Yard] : Prop where
  accurate : Ev (∀ x : V 4, |x 0| ≤ 1 → 0 ≤ defZ x →
    ‖Coord.weyl Yard.g x - √M • launchFig Signal.signal x‖ ≤ M ^ (0.8 : ℝ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
