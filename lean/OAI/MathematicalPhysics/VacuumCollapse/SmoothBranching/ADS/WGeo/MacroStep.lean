module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWGeoPrismLoopAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Rudder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates

/-!
# One-cycle growth and marked velocity

ADS frequency-weight argument.

On the slow time scale `pulse`, we can measure momentum size so that
backward increase along rays has rate at most the reciprocal of
slot `c 9`. This size function is constructed uniformly for the
full time interval of interest, even though we make a fit by
different periodic data according to time `s`.

We state this as a step bound, allowing some error relative to the
predicted step on phase space by the Hamiltonian velocity of the fit.
Also the radial dynamics on the marked family: the momentum step
is predicted by the current, in the reversed-momentum convention
of the reversal analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped DiagGate

open Ultra Ray Wave Wave.WStable
open scoped Real

variable [Request] [Design] [SecMetric] [OptNorm]

structure Medal [Moment] (cost pace : ℝ) (f : Current) (g : Rep) (w : Point → ℝ) : Prop where
  lower (x : Point) : rad x.2 / cost ≤ w x
  upper (x : Point) : w x ≤ rad x.2 * cost
  degree (x : Point) (a : ℝ) (ha : 0 < a) : w (x.1, a • x.2) = a * w x
  lip (x y : Point) (hx : InBand x.2) (hy : InBand y.2) :
    |w x - w y| ≤ cost * ‖pack x - pack y‖
  step (s : ℝ) (hs : |s| ≤ 10/m) :
    ∃ p : Prism, p.Fits g s ∧
      (∀ x y : Point, rad x.2 = 1 →
        ‖pack y - pack x + p.a^2 • p.velocity 0 x‖ ≤ M ^ (1.22 : ℝ) →
        w y ≤ Real.exp (2 * π * pace / (c 9 : ℝ)) * w x) ∧
      ∀ q : V 3, rad q = 1 →
        ‖p.a^2 • (p.velocity 0 (1, -q)).2 + (2 * π * pace) • f.vec q‖ ≤ M ^ (1.08 : ℝ)

variable [Book]

class RayStep [Scene] [GaugeUp] [Rudder] [Puffer] : Prop where
  medal : Ev (∃ w, Medal (d ^ (-(c 149 : ℝ))) pulse Rudder.now Puffer.g w)

attribute [local instance] GaugeUp.diag Rudder.diag Puffer.diag

@[diag_gate] theorem RayStep.diag [Blocks]
    [∀ [Track], GaugeUp] [∀ [Track], Rudder] [∀ [Track], Puffer] [∀ [Track], RayStep] :
    DiagGate RayStep :=
  ⟨(∃ w, Medal (d ^ (-(c 149 : ℝ))) pulse Rudder.now Puffer.g w),
   RayStep.medal, fun h => ⟨h⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
