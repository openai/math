module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerAccuracy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsCalendarDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Dynamics

/-!
# Calibration: detuning of the tickets

The shooting replacement of Xa1.3 for the pin scalar, normalized by
the quadratic coefficient. The prescription is exact on tickets.
Compare Ib1.1 and Ao1.2–Ao1.5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Bichar Pin
open BaseStation (P e)
open EngineConfig (script)

variable [BaseStation] [ECore] [Issue] [Era] [EngineConfig] [PinChoice]

/-- Pin calibration data for a given phase and device. -/
structure PinData (z : Phase) (D : Device) : Prop where
  setup : Setup e P PinChoice.K
  tangent : Tangency e P PinChoice.K z
  src (t : ℝ) : ECore.src t = (pRay e 0 z t).1
  centered : D.Centered e P (cage PinChoice.K) z
  mark : ∀ᶠ j in atTop, D.scale (Issue.e j) P = Era.cal.detune script j

class Pins : Prop where
  data : ∃ z D, PinData z D

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger
