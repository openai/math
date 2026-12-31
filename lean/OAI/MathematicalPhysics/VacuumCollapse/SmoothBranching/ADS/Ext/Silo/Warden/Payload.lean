module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire

/-!
# Warden payload

Raw material for checkpoint reconstruction. The reconstructed nomination
uses `base` as base metric (at output: the incoming bed of that step),
patching for quiet agreement and on main for the far renewals.
Similarly, reconstruction of the bed can use `cot` plus an exact insert
from a sleeve metric.

Use port 580000 of the state bus.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Ultra Stage

/-- Two metric fields and two mask fields. -/
structure Mail where
  base : Cloth ℝ
  cot : Cloth ℝ
  upper : (Fin 4 → ℝ) → ℝ
  lower : (Fin 4 → ℝ) → ℝ
deriving Inhabited

def collect (s : Bus) : Mail := s.get 580000

variable [Request] [Design] [Forecast] [Block] [Script] [Cast]

/-- Output mail. -/
class Payload where
  mail [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Hy Mail

variable [Payload]

stage_state 580000 Payload.mail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
