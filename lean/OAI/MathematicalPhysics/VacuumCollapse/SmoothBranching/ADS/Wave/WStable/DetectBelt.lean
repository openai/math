module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Basics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Erf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Rudder

/-!
# Belt approximations

Local hypotheses on the radial dynamics used for ADS. `drift` and `fade` are coefficients in the
backward transport generator at the scaled latitude and time.
In limit passage on compact sets, allow replacement of the coefficients
by smooth idealizations converging smoothly; we use these to iterate
the generator (on the test side) without high derivatives of errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra WGeo
open scoped ContDiff Topology

namespace Detect

variable [Request] [Design]

def drift [Moment] (f : Current) (y : ℝ) := -f.v (belt*y)
def fade [Moment] (f : Current) (y : ℝ) := -belt * f.r (belt*y)

variable [Scene] [Rudder]

structure BeltFits (v q : Hy (ℝ → ℝ)) (v₀ : ℝ → ℝ) : Prop where
  smoothV : Ev (ContDiff ℝ ∞ v)
  smoothQ : Ev (ContDiff ℝ ∞ q)
  oddV : Ev (Function.Odd v)
  evenQ : Ev (Function.Even q)
  vel (j : ℕ) (y : Hy ℝ) (y₀ : ℝ) : Near (𝓝 y₀) y →
    Near (𝓝 (iteratedDeriv j v₀ y₀)) (iteratedDeriv j v y)
  damping (j : ℕ) (y : Hy ℝ) (y₀ : ℝ) : Near (𝓝 y₀) y →
    Near (𝓝 0) (iteratedDeriv j q y)
  near (y : Hy ℝ) (y₀ : ℝ) : Near (𝓝 y₀) y →
    Ev (|v y - drift Rudder.now y| ≤ d ^ (c 75 : ℝ) ∧
        |deriv v y - deriv (drift Rudder.now) y| ≤ d ^ (c 75 : ℝ) ∧
        |q y - fade Rudder.now y| ≤ d ^ (c 75 : ℝ))

end Detect

open Detect

class BeltLaw [Request] [Design] [Book] [Block] [Rudder] : Prop where
  slope (y : Hy ℝ) (y₀ : ℝ) : Near (𝓝 y₀) y → Ev (deriv (drift Rudder.now) y ≤ 0)
  ideal : ∃ (a : Chamber → ℝ) (v q : Hy (ℝ → ℝ)), (∑ i, a i) ≠ 0 ∧
    BeltFits v q (fun y => ∑ i, a i * erf (y / book.width i))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
