module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalVariationEinAPI

/-!
Version allowing cosmological constant and finite high regularity; see `VarAPI`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau

set_option autoImplicit false

open Filter Set
open scoped ContDiff Topology

class VarFiniteAPI : Prop where
  surface_traps {M : Mfd 4} {g : Lor M} {U : Set M} {P : Mfd 2} {i : P → M} :
    g.Regular 8 U → g.WeakTrap U P i → g.TrapSet U (range i)
  noWeakTrap {M : Mfd 4} {g : Lor M} {U : Set M} :
    g.Regular 8 U → g.NoTrapSet U → g.NoWeakTrap U
  trap_barrier_false {M : Mfd 4} {g : Lor M} {U S : Set M} {p : Tangent M}
      {b : ℝ} {u : M → ℝ} {r δ Λ : ℝ} :
    g.Regular 8 U → (∀ x ∈ U, M.ricci g.mat x = Λ • g.mat x) →
    g.OuterTrapSet U S → p.base ∈ S →
    g.causal p.base p.vec → p.vec ≠ 0 → bil (g.mat p.base) p.vec p.vec = 0 →
    0 ≤ b → g.Lives U p b →
    g.Barrier (g.flow U p b) u r δ →
    (∀ᶠ q in 𝓝 (g.flow U p b).base,
      (∃ s ∈ S, g.Causal U s q) → u (g.flow U p b).base ≤ u q) →
    False
  point_barrier {M : Mfd 4} {g : Lor M} {U : Set M} {p : Tangent M}
      {b : ℝ} {u : M → ℝ} {r δ Λ : ℝ} :
    g.Regular 8 U → (∀ x ∈ U, M.ricci g.mat x = Λ • g.mat x) →
    p.base ∈ U →
    g.causal p.base p.vec → p.vec ≠ 0 → bil (g.mat p.base) p.vec p.vec = 0 →
    0 < b → g.Lives U p b →
    g.Barrier (g.flow U p b) u r δ →
    (∀ᶠ q in 𝓝 (g.flow U p b).base,
      g.Causal U p.base q → u (g.flow U p b).base ≤ u q) →
    δ * b ≤ r

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau
