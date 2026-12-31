module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Tests
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Soft

/-!
# Block U result
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U
open Metric

/-- The gate and access content of Lemma U, in the form needed for the main results.
Access given by finite disk tests (instead of specifying auxiliary saddles). -/
def Spec : Prop :=
  ∀ (G : GateTest 2) (k : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ 1 →
    closedBall 0 δ ⊆ G.D → closedBall 0 δ ⊆ G.A →
  ∃ (m b : ℝ) (C : PC 2 ≃ PC 2) (γ : ℝ → PC 2),
    Soft.Params m b ∧
    G.Return k ε (std 2) (Soft.T m b) C ∧
    Soft.Arc m b γ ∧
    DiskAccess (Soft.T m b) (C ∘ G.exit) δ γ ∧
    DiskAccess (Soft.T m b).symm (C ∘ G.entry) δ (Soft.rev m ∘ γ)

end OAI.MathematicalPhysics.NewtonianGravity.Two.U
