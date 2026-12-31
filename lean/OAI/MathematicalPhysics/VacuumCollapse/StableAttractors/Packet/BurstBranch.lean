module

public import Mathlib.Basic.Complex.Basic

/-!
# Twice-real convention

How to make a real field from one complex branch (the negative
longitudinal frequency branch, in packet applications).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Twice real part, i.e., add the conjugate as well. -/
def realPair {ι : Type} (u : ι → ℂ) : ι → ℝ :=
  fun j => 2 * (u j).re

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
