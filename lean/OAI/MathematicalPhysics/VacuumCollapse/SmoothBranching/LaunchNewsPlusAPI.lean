module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchModelAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsPowerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.QuietCenter

/-!
# Incoming radiation theorem with model asymptotics

A strengthened realization contract; cf. In1, Iq1.1, Iq1.3.
The recovered datum can be taken both Wide and Model AF at all orders.
Also there is an angular target such that, when memory and energy achieve
certain values, one gets even Fine AF and the same ADM four-momentum as
the reference. This interface is intended to compose with the equal-power
cube construction.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open News

class NewsPlusAPI : Prop where
  realize {j : ℕ} {u : Set Data} {d : Data} {m R : ℝ} :
    WideOpen j u → QuietCenter d → d ∈ u → 0 < m → d.StaticEnd m R →
    d.HasADM (tx m 0) ∧
    ∃ (k : ℕ) (s : Set News) (f₀ : News) (J : V 3 → ℝ),
      s.Nonempty ∧ OpenAtOrder k s ∧ PulseDense s ∧
      Power.Center f₀ ∧ (∀ n ∈ sky, ContDiffAt ℝ ∞ J n ∧ 0 < J n) ∧
      (∃ ε > 0, ∀ f, Schwartz f → Control k 3.9 (f - f₀) ε → f ∈ s) ∧
      ∀ f ∈ s, ∃ e ∈ u, (∀ l, Wide l e) ∧ e.ModelAll ∧
        (∀ δ, Power.Match f₀ J δ f → e.Fine m ∧ e.HasADM (tx m 0)) ∧
        ∀ ⦃N : Mfd 4⦄ ⦃g : Lor N⦄ ⦃M : Set N⦄ ⦃σ : V 3 → N⦄,
          g.MG M σ → g.data σ = e → g.Retarded M f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
