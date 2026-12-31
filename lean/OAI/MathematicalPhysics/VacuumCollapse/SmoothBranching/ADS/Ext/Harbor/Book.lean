module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Legacy

/-!
# Reading derivatives of the optical legacy

We will need persistent readings of derivatives in K. The chosen
raw representatives are sufficiently regular for this, at
aperture slightly larger than our working aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra AxK ZoomCalc G

variable [Request] [Design] [Block] [Legacy]

section
variable [Zoom]

/-- Around a tube of interest. We use a narrow width which works for
the whole range of inclinations. -/
def Port.buffer (p : Port) : ℝ := 3 * p.w

structure Port.Recorded (p : Port) : Prop where
  base : ∀ z ∈ p.tube, TameZ (p.atWorld Legacy.lens.base) (disc p.buffer z)
  freq : ∀ z ∈ p.freqDom, TameZ (p.atWorld Legacy.lens.freq) (disc p.buffer z)

end

class Legacy.Book : Prop where
  recorded : standard.Recorded

open Stage Desk in
class Legacy.StableBook [Forecast] [Script] : Prop where
  recorded [Zoom] [Desk] [Compact] [Scenario] : Scenario.lane = .main → scenario.Recorded

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
