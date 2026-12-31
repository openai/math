module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Symbol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseNormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Yard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.TaylorAPI

/-!
# Optical action (ADS Q)

Follow null rays of a pencil solving vacuum through second order
(`Delay.Input`). Use mirror doubling and follow for one full period.
The delay is minus momentum paired with endpoint displacement.

* First order delay is zero.
* Second order: a universal constant times a Wigner expectation,
  in the linearized gravitational state, of the pair moment symbol.
  Its first argument is any twistor labeling the ray (`Delay.OnRay`).

This uses the delay functions of `WGeo.Ray`; these *generate*
the full return coefficients, globally (including grazing).
Thus it's enough to give the scalar formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay

set_option autoImplicit false

public section

open WGeo

class API [OptNorm] : Prop where
  coeff {g : Rep} (h : Normal g) : Ray.Coeff (doubled g)
  delay1 {a : GravOsc} {g h : Rep} (hI : Input a g h)
    (t : ℝ) {p : Ray.Point} (hp : p.2 ≠ 0) :
    Ray.delay1 (doubled g) t p = 0
  delay2 {a : GravOsc} {g h : Rep} (hI : Input a g h)
    {Z : Tw} {t : ℝ} {p : Ray.Point} (hp : OnRay Z t p) :
    Ray.delay2 (doubled g) (doubled h) t p = 2 * qOpt * (expect Z a a).re

namespace Normal
export API (coeff)
end Normal

namespace Input
export API (delay1 delay2)
end Input

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay
