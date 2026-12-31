module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral

/-!
# Ambient arithmetic for sharpness
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Render

open scoped Ac

open Arith
variable {R : Arith}

/-- The mirror lemmas apply. As in `Arith.Mirror.DescentProof` (there with
the API activated). -/
theorem input [ChargeTensorAPI] [Ambient R] : Mirror.Input R where
  law A _ _ _ := by
    rw [CutTilt.degree_append, ← add_assoc]
    exact A.conv_bonus ..
  cost _ _ h one _ := by
    rw [h.d_tRight, one, EReal.coe_one, one_mul]
  profit _ _ h one _ := by
    funext
    rw [h.profit_bonus_tRight, one, one_mul]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Render
