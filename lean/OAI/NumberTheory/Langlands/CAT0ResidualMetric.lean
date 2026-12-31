module

public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.Analysis.Real.Sqrt

/-!
# Residual metric after postulating an L² product splitting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

variable {X Y : Type*} [Dist X] [Dist Y]

def residual (f : X → Y) (x y : X) : ℝ :=
  Real.sqrt (dist x y ^ 2 - dist (f x) (f y) ^ 2)

/-- The map would be an isometry into an L² product upon including an extra
(residual) factor. -/
structure HasResidual (f : X → Y) : Prop where
  dist_le (x y : X) : dist (f x) (f y) ≤ dist x y
  triangle (x y z : X) : residual f x z ≤ residual f x y + residual f y z

end OAI.NumberTheory.Langlands
