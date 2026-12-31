module

public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Linear reachability

Hypothesis used for FIR matching of link shapes and controls (§B and §ZA in Paper I).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Link

/-- Map on raw (shape, control) tangent coordinates across one edge. -/
abbrev Transfer (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X × ℝ →L[ℝ] X × ℝ

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Scalar control reaches arbitrary final shape, with a cost bound. The outgoing
(image) control coordinate on each edge imposes no constraint on the choice of
control for the next edge. -/
def Reach (B : ℝ) (h : ℕ) (m : ℕ → Transfer X) : Prop :=
  ∀ x : X, ∃ (y : ℕ → X) (u : ℕ → ℝ), y 0 = 0 ∧ y h = x ∧
    ∀ i < h, (m i (y i, u i)).1 = y (i + 1) ∧ |u i| ≤ B * ‖x‖

end OAI.MathematicalPhysics.NewtonianGravity.One.Link
