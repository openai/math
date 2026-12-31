module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeAct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PriceTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorGLaunchBeacon

/-!
# Regular and screened station solutions

Part of the reflecting proof (ADS, `isynth`).
Interfaces before rounding.

* `Cleared.x`: regular solution. Chosen already so as to admit nearby
  solutions for arbitrary worthy pilots.
* `Lit.x`: screened solution at the selected pilot. Close to the regular
  solution.

The sensor reads the regular filling in both cases. Both divided and
physical packets given. In particular closeness estimates are available
*after* reinflation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open ZoomCalc Screen

variable [Request] [Design] [Block] [Loom] [Loft] [Vapor]
  [OptNorm] [SecNorm] [Tidy] [Portal] [Through] [Turn] [Wish]

/-- Station solution, divided and physical. -/
structure Sh.Profile (p : Option Pilot) (x : Sh) : Prop where
  success : x.Success p
  divide : x.day.Divide (helm p) Loft.tray false Room.second.hi
  admit (q : ℝ) : Room.second.hi ≤ q → q ≤ 1.1 →
    x.boat.Admit (helm p) (Loft.tray.trim q) false q
  ridge : x.boat.Ridge
  cabin : x.boat.Cabin
  G : x.boat.G (helm p) = 0
  sensor : x.boat.sensor = 0

structure Sh.Wake (x y : Sh) : Prop where
  state : Sh.wallet Room.second.hi (life - c 136 * lumen) (x - y)
  z : Price (life - c 137 * lumen) (x.z - y.z)
  near : x.boat.Near y.boat (life - c 138 * lumen)

variable [Cleared]

class ClearedSuccess : Prop where
  profile : Cleared.x.Profile none
  carry (q : Pilot) : q.Worthy → ∃ x : Sh, x.Profile (some q) ∧ x.Wake Cleared.x

variable [Lit] [Beacon]

class LitSuccess : Prop where
  profile : Lit.x.Profile (some Beacon.pilot)
  wake : Lit.x.Wake Cleared.x

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
