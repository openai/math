module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSensePack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFIndex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Sense -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthQUnit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineReset

-- internal

/-!
# Static planning data

`planBasis`: columns for cancellation.
`planRead`: matrix predicting coefficients in those columns.
`gHat`: frame gap estimator.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth.Sense ER

-- begin internal

namespace PlanProof
variable [Epoch]

private def samples : ℋ (TenF → Pack) :=
  fun h prev => unitSample h (if prev then 0-1 else 0)

/-- Feasible noisy measurements on the normalized test class. -/
private def Fits (h : ℋ TenF) (y : ℋ Pack) : Prop :=
  Clean h ∧ K.Bd (-0.45) (samples h - y)

end PlanProof

-- end internal

/-- Joint choice via near-maximal volume compression,
using the sample vector of a normalized clean variation (current and
previous launch). -/
def planKit [Epoch] :
    (ℋ (Fifth.Sense.Cell → TenF)) × (ℋ (Pack →L[ℝ] Fifth.Sense.Cell → ℝ)) := /-impl-/
  Classical.epsilon (Function.uncurry (Compressed K (-0.45) 0.001 PlanProof.Fits))

def planBasis [Epoch] : ℋ (Fifth.Sense.Cell → TenF) := planKit.1

def planRead [Epoch] : ℋ (Pack →L[ℝ] Fifth.Sense.Cell → ℝ) := planKit.2

def gHat [Epoch] : ℋ (Pack →L[ℝ] FVec) := /-impl-/
  ∑ i : Fifth.Sense.Cell,
    ((ContinuousLinearMap.proj i).comp planRead).smulRight (frameGap (planBasis i) 0)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
