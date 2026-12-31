module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionDefs

/-!
# Packing the gas, support cone convention
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

/-- Threshold used for the support cone of the original construction.
A strictly smaller threshold (larger cone) is used in vacuum correction. -/
def lip : ℝ := (Real.sqrt (1 + (0.25 : ℝ)^2))⁻¹

variable {d : ℕ}

/-- Like `Gas` with no bounds or regularity; enough for packing to lose no information. -/
structure RepGas (w : ℕ) (b : X d → X 3 → ℝ) : Prop where
  zeroX (p) : b 0 p = 0
  zeroP (x) : b x 0 = 0
  hom (x p) (t : ℝ) : 0 < t → b x (t • p) = t⁻¹ ^ w * b x p

/-- Pack a gas field in dilation coordinates with a window restricting momentum
to the shell [1,2]. Last three coordinates encode spatial momentum. -/
def pack (b : X d → X 3 → ℝ) (y : X (d+3)) : ℝ :=
  let x := fun i : Fin d => y (i.castAdd 3)
  let p := (len x)⁻¹ • fun j : Fin 3 => y (j.natAdd d)
  window (len p) * b x p

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
