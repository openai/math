module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Gate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Rudder

/-!
# One- and two-step return tests

See ADS Y setup and marked-ray rates (past evolution).

`YardRepeat`: the exact geometry gives exact returns; phase coherence of
wall cuts also gives π-repeatability of the one-step return.

`Calibration`: the two-step drift has no first-order term.
`YardStep`: the two-step drift tests the averaged current on marked rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Years Ray Yard
open scoped Real

variable [Request] [Design] [Scene] [Yard]

class YardRepeat : Prop where
  long : Ray.Close sky
  circ : Ray.Close dome
  returns : Ev (Ray.Returns sky reach)
  returns_circ : Ev (Ray.Returns dome span)
  step : Ev (∀ j : ℤ, |time j| ≤ reach → |time (j+2)| ≤ reach → ∀ p : V 3, rad p = 1 →
    ‖Ray.mark sky j (j+1) p - Ray.mark sky (j+1) (j+2) p‖ ≤ m ^ (0.7 : ℝ))

class Calibration : Prop where
  loop : Ev (∀ t : ℝ, |t| ≤ reach/2 → ∀ x : Point, rad x.2 = 1 →
    ‖pack (flow sky .pos t (t+2*π) x) - pack x‖ ≤ M ^ (0.85 : ℝ))

class YardStep [Pace] [Rudder] : Prop where
  move : Ev (∀ j : ℤ, j % 2 = 0 → |time j| ≤ reach → |time (j+2)| ≤ reach →
    ∀ (n n' : S2) (e e' : ℝ), 0 < e →
      (Ray.mark sky j (j+2) (e • n.val) = e' • n'.val ∨
       Ray.mark sky j (j+2) (-(e • n.val)) = -(e' • n'.val)) →
      Rudder.now.Step n e n' e')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
