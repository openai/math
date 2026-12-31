module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCur
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBase

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned

-- internal

/-!
# Low metric

A low-pass version of gStar as in Beam.1. Downstream of clipping and
filling, upstream of the final controller and radiation prescription.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

-- begin internal

namespace LowPass

open ER
variable [Epoch]

def width : ℋ ℝ := K.val ^ (-z)

def region : ℋ (Set (X 4)) :=
  {x ∈ wedge 58 | rimDelta ≤ dist x (chart (X.cons (x 0) Cyl.focus))}

def mask : ℋ (X 4 → ℝ) := fog region width

def base : ℋ TenF := K.blur .omni width gStar

/-- The restoration term. -/
def restore : ℋ TenF := fun x => mask x • (gStar - base) x

end LowPass

-- end internal

/-- Global spacetime low pass; restore where we need exact agreement.
See LowAPI. -/
public def g0 [Epoch] : ℋ ER.TenF := /-impl-/
  LowPass.base + LowPass.restore

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
