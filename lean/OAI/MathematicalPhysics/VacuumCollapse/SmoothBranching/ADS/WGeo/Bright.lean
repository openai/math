module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Yard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Slots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Camera.HeadlineCamera

/-!
# Brightness test

Contract: on a late (end of reversal) slab, a box signal at the primary
scale, for the compact Weyl curvature of the yard metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

public section

open Ultra Years Wave

/-- Clock calibration and curvature signal, at the scale `d ^ Bb`. -/
class Bright [Request] [Design] [Scene] [Pace] [Yard] : Prop where
  rate : Ev (sigma ∈ Set.Icc (M * (d ^ Bb) ^ (-0.7 : ℝ)) (M * (d ^ Bb) ^ (-1.3 : ℝ)))
  bright : Ev (Camera.Signal (d ^ Bb) Yard.g)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
