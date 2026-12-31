module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitOptic

/-! # Coordinates in the plane geometry at a gate -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Label

variable (L : Label)

/-- Wave vector (raised phase gradient). -/
def ray : X 4 := X.cons L.freq (L.freq • L.dir)

/-- Point at abstract time zero as a function of label. -/
def lift : Mat 4 3 :=
  Mat.tp ![X.cons 0 L.e₁, X.cons 0 L.e₂, X.cons 0 (L.freq⁻¹ • L.dir)]

/-- Ray coordinates with t-derivative equal to wave vector. -/
def rayAt (y : X 3) (t : ℝ) : X 4 := L.lift.mv y + t • L.ray

end Label
end

namespace Tx

/-- Inverse transmission on labels of a wire with affine forward map. -/
def back (m : Tx) (y : X 3) : X 3 := m.A.inv.mv (y - m.d)

end Tx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
