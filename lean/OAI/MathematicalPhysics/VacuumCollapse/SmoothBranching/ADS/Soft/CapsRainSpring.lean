module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsTangent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsRainEar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Calibration

/-!
# Accuracy of the angular forcing

Beyond the basic costs, for probing the ultra coordinates we need:
* an approximation, at a sharp rate, by forcing on empty space
  (with conormal regularity and cancellation against the free waves);
* the test against the approximate Jacobi columns. This is calibrated by
  the optical readings of the columns.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section

open Ultra RM Years Wave.WStable WGeo
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

variable [Request] [Design] [Scene] [Pace] [Angel] [Rain] [Lumen] [Yard]

class TangentRain : Prop where
  fresh [Span] [GoodSpan] : Ev (tT = fullT) →
    ∃ f : Hy (ℕ → Dens → Wave), ∀ {j : Hy ℕ} {ρ : Hy Dens},
      RainDay j ρ →
      Parcel (paneAt (date j)) (m * Real.sqrt M) (rain j ρ) (f j ρ)
  sprung [Span] [GoodSpan] {j : Hy ℕ} {ρ : Hy Dens} :
    Ev (tT = fullT) → RainDay j ρ →
    Ev (‖valve (prize (rain j ρ)) + (2 * m) • sound ρ j‖ ≤ m * M ^ (0.66 : ℝ))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
