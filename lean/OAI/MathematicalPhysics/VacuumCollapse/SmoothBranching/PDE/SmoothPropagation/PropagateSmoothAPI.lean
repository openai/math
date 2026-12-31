module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Defs

/-!
# Smoothness propagation on a finite domain

Contract for the PDE smooth persistence argument in Aj2.3. We express smoothness near a
set as smoothness on neighborhood germs: for each point, eventually `ContDiffAt ℝ ∞`.
(The “eventually” matters: a single `ContDiffAt ℝ ∞` could have order-dependent
neighborhoods.) By contrast, for a fixed finite order we can simply use the pointwise
`ContDiffAt`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

public section

open Set Filter
open scoped Topology ContDiff

class SmoothPropagation : Prop where
  /-- A finite-regularity solution, for a smooth wave equation with smooth sources
  (locally given by the residual), is smooth near the compact region `K` if smooth near
  the inflow `K ∩ B`. Dependence on the inflow is tested by strict past steps. -/
  smooth {P E : Type}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (W : Wave P E) (K B : Set (V 4))
      (hK : IsCompact K) (hB : IsClosed B)
      (p : V 4 → P) (u : V 4 → E)
      (hreg : ∀ x ∈ K, ContDiffAt ℝ 22 u x)
      (hp : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ p y)
      (dom : ∀ x ∈ K, (p x, u x) ∈ W.dom)
      (hres : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (W.resid p u) y)
      (past : ∀ x ∈ K, x ∉ B → PastStep (W.metric p u) K x)
      (inflow : ∀ x ∈ K ∩ B, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y) :
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
