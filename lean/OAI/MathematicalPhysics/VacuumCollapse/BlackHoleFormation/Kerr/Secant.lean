module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Tame

/-!
# Exterior evolution, with first-order dependence

Strengthened solver specification. For a quadruple of inputs all very close
in the weighted norm, with controlled secants there, if the secants agree to
first order in the interior then so do the outputs'.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

structure IsEvolution (k n : ℕ) (C δ : ℝ) (p : V 4)
    (E : (V 4 → Mat 4 4) → (V 4 → Mat 4 4)) : Prop where
  solves (g η) : η ≤ δ → Input n p g η →
    (∀ z ∈ Cylinder, z 0 < 0.001 → E g z = g z) ∧
    ∃ m, Settles k p (E g) m (C * η)
  lip (g g' η) : Input n p g δ → Input n p g' δ →
    InClose n g g' η → OutClose k (E g) (E g') (C * η)
  secant (θ : Quad) (g : Hy (Four → V 4 → Mat 4 4)) :
    Ev (∀ a, Input n p (g a) δ) →
    θ.Tame (InClose n) g → θ.Calm InSlab g →
    θ.Calm Cylinder (fun a => E (g a))

class FlowAPI : Prop where
  evolve (k : ℕ) :
    ∃ (n : ℕ) (C δ : ℝ), k ≤ n ∧ 0 < C ∧ 0 < δ ∧
    ∀ p : V 4, ‖p‖ ≤ δ → ∃ E, IsEvolution k n C δ p E

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
