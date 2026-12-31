module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalVariationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuum

/-!
# Trap barrier argument interface

A trapped surface yields a `TrapSet`: only two test trajectories are needed
at the start of a first-arrival null geodesic in the second variation
argument. Rather than an endpoint surface we use an optical function
more directly: its differential fixes the final null direction up to
scale, and its Hessian on screen vectors is strictly negative. This is
the sign corresponding to a section with positive definite outward
second form at the endpoint.

See the trapped-surface step of Ij2.2.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Filter Set
open scoped Matrix ContDiff Topology

namespace Lor

variable {M : Mfd 4} (g : Lor M)

/-- Test curves in a set, with orthonormal velocities at `x`, such that
the sum of initial accelerations paired with either null normal gives
a nonnegative number (corresponds to expansion nonpositive). -/
structure TrapPaths (S : Set M) (x : M) (c : Fin 2 → ℝ → M) : Prop where
  cd : ∀ j, CdAt line M 2 (c j) 0
  base : ∀ j, c j 0 = x
  mem : ∀ j, ∀ᶠ s in 𝓝 0, c j s ∈ S
  orth : ∀ j l, bil (g.mat x) (vel M (c j) 0) (vel M (c l) 0) = if j = l then 1 else 0
  trap : ∀ k, g.causal x k → k ≠ 0 → bil (g.mat x) k k = 0 →
    (∀ j, bil (g.mat x) k (vel M (c j) 0) = 0) →
    0 ≤ ∑ j, bil (g.mat x) k (M.accel g.mat (c j) 0)

structure TrapSet (U S : Set M) : Prop where
  compact : IsCompact S
  nonempty : S.Nonempty
  subset : S ⊆ U
  paths : ∀ x ∈ S, ∃ c, g.TrapPaths S x c

def NoTrapSet (U : Set M) : Prop := ¬ ∃ S, g.TrapSet U S

/-- One-sided tangent support at x by a vector k via the metric. -/
def Supports (S : Set M) (x : M) (k : V 4) : Prop :=
  ∀ c : ℝ → M, CdAt line M 2 c 0 → c 0 = x → (∀ᶠ s in 𝓝[>] 0, c s ∈ S) →
    bil (g.mat x) k (vel M c 0) ≤ 0

/-- As for TrapPaths, but expansion sign only required for supports. -/
structure OuterPaths (S : Set M) (x : M) (c : Fin 2 → ℝ → M) : Prop where
  cd : ∀ j, CdAt line M 2 (c j) 0
  base : ∀ j, c j 0 = x
  mem : ∀ j, ∀ᶠ s in 𝓝 0, c j s ∈ S
  orth : ∀ j l, bil (g.mat x) (vel M (c j) 0) (vel M (c l) 0) = if j = l then 1 else 0
  trap : ∀ k, g.causal x k → k ≠ 0 → bil (g.mat x) k k = 0 → g.Supports S x k →
    (∀ j, bil (g.mat x) k (vel M (c j) 0) = 0) →
    0 ≤ ∑ j, bil (g.mat x) k (M.accel g.mat (c j) 0)

/-- Also allows solid traps (only the outward future null expansion on
the boundary needs to be nonpositive). -/
structure OuterTrapSet (U S : Set M) : Prop where
  compact : IsCompact S
  nonempty : S.Nonempty
  subset : S ⊆ U
  paths : ∀ x ∈ S, ∃ c, g.OuterPaths S x c

def NoOuterTrapSet (U : Set M) : Prop := ¬ ∃ S, g.OuterTrapSet U S

theorem TrapSet.outer {g : Lor M} {U S : Set M} (h : g.TrapSet U S) :
    g.OuterTrapSet U S :=
  { h with
    paths := fun x hx => by
      obtain ⟨c, t⟩ := h.paths x hx
      exact ⟨c, { t with trap := fun k hc hn hz _ => t.trap k hc hn hz }⟩ }

/-- A local second variation barrier at a future null direction, modeled on
an optical function for a strictly expanding outgoing null congruence.
The Hessian on every unit screen vector is required ≤ `-δ`. -/
structure Barrier (p : Tangent M) (u : M → ℝ) (r δ : ℝ) : Prop where
  cd : CdAt M line 2 u p.base
  r_pos : 0 < r
  δ_pos : 0 < δ
  du : ∀ v, (jac M line u p.base *ᵥ v) 0 = -r * bil (g.mat p.base) p.vec v
  hess : ∀ c : ℝ → M, CdAt line M 2 c 0 → c 0 = p.base →
    bil (g.mat p.base) (vel M c 0) (vel M c 0) = 1 →
    bil (g.mat p.base) p.vec (vel M c 0) = 0 →
    deriv (deriv (u ∘ c)) 0 ≤ -δ - r * bil (g.mat p.base) p.vec (M.accel g.mat c 0)

end Lor

namespace Cau

class VarAPI : Prop where
  noWeakTrap {M : Mfd 4} {g : Lor M} {U : Set M} :
    g.Vacuum ∞ U → g.NoTrapSet U → g.NoWeakTrap U
  /-- The second variation contradiction. There cannot be a first-arrival
  null geodesic in vacuum from a trapped set to a strict barrier.
  The first arrival condition is stated directly as local minimality
  of the barrier function in the causal future of `S`. -/
  trap_barrier_false {M : Mfd 4} {g : Lor M} {U S : Set M} {p : Tangent M}
      {b : ℝ} {u : M → ℝ} {r δ : ℝ} :
    g.Vacuum ∞ U → g.OuterTrapSet U S → p.base ∈ S →
    g.causal p.base p.vec → p.vec ≠ 0 → bil (g.mat p.base) p.vec p.vec = 0 →
    0 ≤ b → g.Lives U p b →
    g.Barrier (g.flow U p b) u r δ →
    (∀ᶠ q in 𝓝 (g.flow U p b).base,
      (∃ s ∈ S, g.Causal U s q) → u (g.flow U p b).base ≤ u q) →
    False

end Cau

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
