module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalObserverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.Panels

/-!
# Horizon passage

Terminology for Theorems A and C. Throughout, `M` is the development,
`σ` its initial surface, `P` a larger spacetime on the same ambient manifold
and `g` the physical metric in both.

* `Passage`: one extension with horizon crossing and observer properties.
* `Signal`: an emitter communicates with the whole horizon.
* `Receives`: a specified observer receives light from late emissions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology

variable {N : Mfd 4} (g : Lor N)

/-- Full domain of dependence, defined using endless causal curves. -/
def depend (P A : Set N) : Set N :=
  {x ∈ P | ∀ p, g.Line P p → x ∈ range p → ∃ t, p t ∈ A}

/-- Future domain of dependence (all past-inextendible causal curves from x meet A). -/
def futureDepend (P A : Set N) : Set N :=
  {x ∈ P | ∀ p, g.reverse.Ray P p → p 0 = x → ∃ t : ℝ, 0 ≤ t ∧ p t ∈ A}

/-- Future Cauchy horizon H⁺(A) = closure(D⁺(A)) ∖ I⁻(D⁺(A)), in P. -/
def horizon (P A : Set N) : Set N :=
  (P ∩ closure (g.futureDepend P A)) \ g.chronPast P (g.futureDepend P A)

/-- A strongly causal vacuum extension with horizon H, and typical crossing by
freely falling observers. Stated for use together with development (`g.Dev`). -/
structure Passage (k : ℕ∞ω) (M : Set N) (σ : V 3 → N) (P H : Set N) : Prop where
  vacuum : g.Vacuum k P
  strong : g.StronglyCausal P
  subset : M ⊆ P
  past : g.PastSet P M
  frontier_eq : P ∩ frontier M = H
  nonempty : H.Nonempty
  observers : g.ObserverExit P M H σ
  acausal : g.Acausal P (range σ)
  depend_eq : g.depend P (range σ) = M
  horizon_eq : g.horizon P (range σ) = H

/-- Along an emitter (on (a,0)), all emissions can signal every physical horizon
point in P, even though they ultimately escape every compact of P ∪ B, with B
the ordinary conformal completion of M. Late emissions are to the future of Σ. -/
structure Signal (M : Set N) (σ : V 3 → N)
    (P H B : Set N) (a : ℝ) (γ : ℝ → Tangent N) : Prop where
  escape : ∀ K, IsCompact K → K ⊆ P ∪ B → ∀ᶠ t in 𝓝[<] 0, (γ t).base ∉ K
  late : ∀ᶠ t in 𝓝[<] 0, (γ t).base ∈ g.chronFuture M (range σ)
  reach : ∀ t ∈ Ioo a 0, ∀ y ∈ H, g.Chron P (γ t).base y

/-- Light via a nonconstant null geodesic segment. -/
def Light (M : Set N) (x y : N) : Prop :=
  ∃ (p : Tangent N) (t : ℝ),
    p.base = x ∧ p.vec ≠ 0 ∧ g.IsCausal p ∧ g.normSq p = 0 ∧
      0 < t ∧ g.Lives M p t ∧ g.pos M p t = y

/-- Before time T the observer receives light (within M) from every sufficiently
late point on the emitter. Moreover first such receptions tend to T. -/
def Receives (M : Set N) (σ : V 3 → N)
    (γ : ℝ → Tangent N) (l : Initial) (T : ℝ) : Prop :=
  let p := g.launch σ l
  (∀ t ∈ Ico 0 T, g.Lives M p t) ∧
  ∀ s ∈ Ico 0 T, ∀ᶠ t in 𝓝[<] 0, ∃ u, s < u ∧
    IsLeast {v ∈ Ico 0 T | g.Causal M (γ t).base (g.pos M p v)} u ∧
    g.Light M (γ t).base (g.pos M p u)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
