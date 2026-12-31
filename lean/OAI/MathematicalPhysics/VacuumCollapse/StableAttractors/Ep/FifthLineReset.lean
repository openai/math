module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketMemory

/-!
# Printing resets and frame gaps

Use the same reset formula for emission, the prescribed incoming
radiation, and the memory/feedback calculation. Under a variation,
include both the change back from canonical chart and the scalar bias;
the bias drops out of full-minus-low, so isn't needed in prescribing
the higher part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Fifth Packet ER

variable [Epoch] [Cur]

/-- Printing reset, on physical branch coordinates. At h=1 this gives the
ordinary order-one symbol. Print-centered nominal chart. -/
def reset (r : ℝ) (i : ℤ) (l : LF) (h : ℝ) : Symbol (Fin 2) (Fin 2) :=
  fun z => (Scope.mk K r).back (printGlass false 0 0) (printChange i l) h z +
    (4 * h * printBias i l) • 1

/-- Weight-through-zero projection (phase and Weyl order zero). -/
def resetF (i : ℤ) (l : LF) : FVec :=
  let x := FVec.back (printGlass false 0 0) (printChange i l) 0
  FVec.mk x.low (x .scalar + 4 * printBias i l)

def rFrame (h : TenF) (i : ℤ) : FVec :=
  resetF i (linLowLF h)

/-- Mismatch with frame transport. -/
def frameGap (h : TenF) (i : ℤ) : FVec :=
  -frameJump h (rFrame h) (scaleCoeff h) i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
