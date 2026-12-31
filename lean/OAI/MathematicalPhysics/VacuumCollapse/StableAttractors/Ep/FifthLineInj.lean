module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFIndex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCur

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.InjOne -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstCP

-- internal

/-!
# Linear injection of incoming radiation into the nominal engine problem

Deterministic internal map of the metric increment, discrete frame and
scale-setting variation. For each packet one linearizes the flight
from its early epoch, including both high chart reset and frame response;
the slot cutoff of the resulting wave incurs acceleration there.
We prescribe this term as part of the engine equation at linear
order. Linearity is modulo negligible errors, on suitable inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

/-- Acceleration prescription in Eulerian coordinates (linear part only). -/
def inject [Epoch] : ℋ (ER.TenF → (ℤ → FVec) → (ℤ → ℝ) → ER.TenF) := /-impl-/
  fun h F M => Packet.chorus (Line.injOne (h, F, M))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
