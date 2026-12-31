module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords

/-!
# Mixed normalization clock

Used in the switch between master and exterior charts for EXLow and
ribbon geometry. `mix .inner` through the extended master radius `r < 1.5`.
On the inner chart it is `dtCov` through radius .74. Near radius .8 in
that chart it is exactly the exterior time differential.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Cyl

def switchWeight (radius : ℝ) : ℝ :=
  Real.smoothTransition (25 * (radius - 0.75))

def mix : Side → X 4 → X 4
  | .inner, x =>
      (1 - switchWeight (rad x)) • dtCov +
      switchWeight (rad x) • jac (cross .inner) x 0
  | .outer, x =>
      (1 - switchWeight (r .outer x)) • jac (cross .outer) x 0 +
      switchWeight (r .outer x) • dtCov

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
