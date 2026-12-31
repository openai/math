module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.RawQ

/-!
# Lightly computable constants

Paper I, "Power laws from computable approximations".
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open NC

/-- Blank (no operand bits), at scale 2^k. -/
def lightCtx : Ctx ℕ := Ctx.blank (fun k => 2^k) ⊤

def Light (x : ℝ) : Prop :=
  ∃ (r : ℝ) (q : ℕ → ℝ), RunsQ (.rate r) lightCtx q ∧
    ∀ k, |x - q k| ≤ ((2 : ℝ)^k)⁻¹

end OAI.MathematicalPhysics.NewtonianGravity.One
