module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketMemory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineInj

/-!
# Nominal linearized operator with slots

This is the operator we invert in powers on the working cylinder.
Its acceleration uses an independent variation in scale bumps M. In the
full-law derivative these would be set to the scale readings; thus we add the
scale consistency equation. Frame values are post-jump at the early times;
the frame equation yields jump increments.

For estimates and inversion see Interior.Core.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

variable [Epoch] [Cur]

/-- Slot injection (linear prescription). -/
def shot (u : XState) : ER.TenF := inject u.h u.F u.M

/-- Mismatch in discrete frame evolution; see Third.Packet.Memory. -/
def jump (u : XState) : ℤ → FVec := frameJump u.h u.F u.M

/-- Nominal operator: acceleration, jump, scale discrepancy. -/
def nominal (u : XState) : XState :=
  (varF u.h u.M - shot u, jump u, u.M - scaleCoeff u.h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
