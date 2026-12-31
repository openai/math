module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Data
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Screen.APIAlgebraScreen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar

/-!
# Physical angular energy

Following ADS Y (screen reading). The quotient by `2 * weight` is the
calibration for the convention in which packet energy has a factor 1/2.
We read on the physical hemisphere; the whole operation is to be
reflected for the other hemisphere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Years Action

variable [Request] [Design] [Moment]

/-- Radial cutoff on the launch annulus. -/
def iris (r : ℝ) : ℝ :=
  Real.smoothTransition (20 * (r / r0) - 17) *
    Real.smoothTransition (23 - 20 * (r / r0))

variable [Dial] [Fleet] [Strip.Seed] [StagePt]
variable [Voyage] [UIdx] [Aim]

def rho (t : ℝ) (n : V 3) : ℝ :=
  (2 * m)⁻¹ *
    ∫ r : ℝ,
      let q := S3.exp (r • n)
      let p := (t, q)
      let e := (pump p).solder
      let v := paper (Strip.seed control) p
      Real.sin r ^ 2 * iris r ^ 2 / Screen.weight q e n * scrSq (Screen.read e n v)

/-- Averaging kernel in the actual overlap, between strip times 1 and 2. -/
def lerp (t : ℝ) : ℝ :=
  r2⁻¹ * Ramp.root ((t - Strip.time 1) / r2) ^ 2

/-- Average in the actual overlap. -/
def angle (n : V 3) : ℝ :=
  ∫ t, lerp t * rho t n

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate
