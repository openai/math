module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

-- internal

/-!
# Crossing through a time translation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

public section
noncomputable section

lemma cross_tick (s : Side) (L : ℝ) (x : X 4) :
    cross s (x + X.cons L 0) = cross s x + X.cons (-L) 0 := /-impl-/ by
  cases s with
  | inner => exact cross_echo .inner L x
  | outer =>
    simpa only [Side.other, echo, neg_neg] using cross_echo .outer (-L) x

lemma cross_jac_tick (s : Side) (L : ℝ) (x : X 4) :
    jac (cross s) (x + X.cons L 0) = jac (cross s) x := /-impl-/
  jac_of_shift (cross_tick s L) x

lemma cross_jac_echo (s : Side) (L : ℝ) (x : X 4) :
    jac (cross s) (echo s L x) = jac (cross s) x := /-impl-/ by
  rw [echo_eq, cross_jac_tick]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
