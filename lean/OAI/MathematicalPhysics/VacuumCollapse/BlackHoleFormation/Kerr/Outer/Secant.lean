module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Tame

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.Ultra SmoothBranching.CEFE

structure IsSolver (k N : ℕ) (C δ : ℝ) (p : V 4)
    (f : (V 4 → Raw) → Hist) : Prop where
  solves (u) : Germ p u → Small N (u - Model.raw p) δ →
    Solves p u (f u) ∧
    ∀ b : ℝ, 0 < b → Small N (u - Model.raw p) b →
      Estimate full k (Hist.errA (f u)) (perr (f u)) (C*b)
  lip (u v) : Germ p u → Germ p v →
    Small N (u - Model.raw p) δ → Small N (v - Model.raw p) δ →
    ∀ b : ℝ, 0 < b → Small N (u - v) b →
      Estimate full k (Hist.errA (f u) - Hist.errA (f v)) (perr (f u) - perr (f v)) (C*b)
  secant (θ : Quad) (u : Hy (Four → V 4 → Raw)) :
    Ev (∀ a, Germ p (u a) ∧ Small N (u a - Model.raw p) δ) →
    θ.Tame (fun g g' => Small N (g - g')) u → θ.Calm base u →
    θ.Calm full (fun a => (f (u a)).u)

class GermAPI : Prop where
  solve (k : ℕ) :
    ∃ (N : ℕ) (C δ : ℝ), k ≤ N ∧ 0 < C ∧ 0 < δ ∧
    ∀ p : V 4, ‖p‖ ≤ δ → ∃ f, IsSolver k N C δ p f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer
