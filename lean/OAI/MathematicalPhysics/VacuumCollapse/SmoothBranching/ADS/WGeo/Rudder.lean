module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyBase
public import Mathlib.Algebra.Group.EvenFunction

/-!
# The averaged radial dynamics

Compare ADS, §H radial acceleration. Momentum velocity for the
marked rays, in *future* and in slow-time units. We encode the
averaged current, including longitude speed. The approximation
required in the reversal will be through some higher power of M
on each step, using this current. It includes even very small
steering effects.

* `Rudder`: our current, use also after taking a diagonal.
* `RudderOK`: basic regularity, size and growth properties.
* Further properties and uses, including the equatorial transition
  law before taking a diagonal, elsewhere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Years
open scoped Real ContDiff

/-- An axial momentum velocity; arguments are latitude sine z. -/
structure Current where
  /-- Log-energy speed. -/
  r : ℝ → ℝ
  /-- Meridional speed divided by latitude cosine. -/
  u : ℝ → ℝ
  /-- Longitude speed. -/
  spin : ℝ → ℝ

/-- Speed in z. -/
def Current.v (f : Current) (z : ℝ) : ℝ :=
  (1 - z ^ 2) * f.u z

/-- Velocity at unit momentum. -/
def Current.vec (f : Current) (p : V 3) : V 3 :=
  let z := p 2
  let e : V 3 := Pi.single 2 1
  f.r z • p + f.u z • (e - z • p) + f.spin z • cross3 e p

variable [Request] [Design]

/-- The test for fitting the current on one step of length 2π, going
into the past. Use with arbitrary positive energies. -/
def Current.Step [Moment] [Tempo] (f : Current) (n : S2) (e : ℝ) (n' : S2) (e' : ℝ) : Prop :=
  ‖(e' / e) • n'.1 - (n.1 - (2 * π * sigma) • f.vec n.1)‖ ≤ M ^ (1.04 : ℝ)

structure Current.Base [Moment] (f : Current) : Prop where
  smooth_r : ContDiff ℝ ∞ f.r
  smooth_u : ContDiff ℝ ∞ f.u
  smooth_spin : ContDiff ℝ ∞ f.spin
  even_r : Function.Even f.r
  odd_u : Function.Odd f.u
  even_spin : Function.Even f.spin
  energy (z) : |z| ≤ 1 → 1.002 ≤ f.r z
  size (z) : |z| ≤ 1 →
    |f.r z| + |f.u z| + |f.spin z| ≤ d ^ (-(c 145 : ℝ))
  slope (z) : |z| ≤ 1 →
    |deriv f.r z| + |deriv f.u z| + |deriv f.spin z| ≤ d ^ (-(c 145 : ℝ))

class Rudder [Scene] where
  now : Hy Current

@[instance_reducible] def Rudder.diag [Blocks] [Diag] [∀ [Track], Rudder] : Rudder where
  now := takeDiag Rudder.now

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Rudder.diag

class RudderOK [Scene] [Rudder] : Prop where
  base : Ev Rudder.now.Base

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
