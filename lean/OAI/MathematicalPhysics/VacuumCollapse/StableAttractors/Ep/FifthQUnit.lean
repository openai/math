module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthQDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrism
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPlanGain

/-!
# Rescaled detector output

Shared with the planner. See `Q.Sense`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open ER Fifth

/-- Evaluated at small scale, in session (launch) indexing. -/
def unitSample [Epoch] [Cur] (h : TenF) (i : ℤ) : Probe → Bool → ℂ :=
  planGain • sampleQ (planGain⁻¹ • h) (i + probeLag)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
