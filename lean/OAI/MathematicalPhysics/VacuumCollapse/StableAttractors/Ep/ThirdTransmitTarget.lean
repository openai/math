module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Rounding the phase shift
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

variable [Epoch] [Cur]

/-- Width-scaled offset, phase component rounded to a multiple of 2π/K. -/
def txOffset (p : Port) : X 3 :=
  let y := H.val⁻¹ • (optic.tx p).d
  let r := 2 * Real.pi / K.val
  ![y 0, y 1, r * ⌊y 2 / r⌋]

/-- Transmission target in physical (not width) labels. -/
def txTarget (p : Port) (y : X 3) : X 3 :=
  (optic.tx p).A.mv y + txOffset p

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
