module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Frequency

/-!
# Outer exact passage: Picard and coercivity

The core estimates use mixed slice energies and negligible or moderate
sizes, but the consequences needed for exact passage are simpler.
For a smooth approximate orbit `G` as found after the frequency argument:

* The finite Picard problem: we can produce arbitrarily long chains
  close to G, as far in negative time as desired. Furthermore small
  *ancient chains* are unique. Both for exact representatives.
* At G, or after a change negligible on work 20, the linear equations
  admit an a-priori estimate on entire past prefixes. No growth weights
  or cap hypotheses left.

This is the interface to taking limits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Accelerate FastAdditive SpaceMemo SpaceCache

open ER Set

variable [Epoch]

section
variable [Cur]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative bounds, through n. -/
def Bound (n : ℕ) (a : ℝ) (D : Set (X 4)) (u : Field E) :=
  ∀ w : List (Fin 4), w.length ≤ n → ∀ x ∈ D, ‖pds w u x‖ ≤ a

/-- W = work 20, through time t. -/
def pre (t : ℝ) : Set (X 4) :=
  {x ∈ work 20 | x 0 ≤ t}

/-- Exact control on past prefixes. No uniformity in K required here. -/
def ExactBound (n : ℕ) (g : TenF) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (e : Job) (t : ℝ) (u : e.Field),
    COn (n+10 : ℕ) u (work 20) →
    (∃ M, Bound (n+10) M (pre t) u) →
    ∀ a : ℝ, 0 ≤ a → Bound (n+4) a (pre t) (op e g u) → Bound n (C*a) (pre t) u

/-- Picard recurrence at x. By Seat.exact_step, at a fixed point
(trying the increment u, next increment v, u=v) this is law.F (G+u) = 0
at x, under the hypotheses there. -/
def RecAt (G u v : TenF) (x : X 4) : Prop :=
  law.F G x + pert .red G (bump G u) v x + remainderF G u x = 0

/-- Small chain of increments (not the full metrics). -/
def Small (n : ℕ) (a : ℝ) (u : ℕ → TenF) :=
  ∀ j, COn n (u j) (work 20) ∧ Bound n a (work 20) (u j)

/-- Small chains satisfying the Picard recurrence for the first m
links from the final iterate, after time −m. Indexed backwards. -/
def FiniteChains (G : TenF) (n : ℕ) (a : ℝ) :=
  ∀ m : ℕ, ∃ u : ℕ → TenF, Small n a u ∧
    ∀ j < m, ∀ x ∈ work 20, -(m : ℝ) ≤ x 0 → RecAt G (u (j+1)) (u j) x

/-- Small chain satisfying all links for all time. -/
def Ancient (G : TenF) (n : ℕ) (a : ℝ) (u : ℕ → TenF) :=
  Small n a u ∧ ∀ j, ∀ x ∈ work 20, RecAt G (u (j+1)) (u j) x

def UniqueChains (G : TenF) (n : ℕ) (a : ℝ) :=
  ∀ u v, Ancient G n a u → Ancient G n a v → ∀ j, EqOn (u j) (v j) (work 20)

end

/-- Core estimates for going from an approximate solution in
powers to exact representatives. -/
structure Core (G : ℋ TenF) : Prop extends Base G where
  chains (n : ℕ) : ∃ a : ℋ ℝ, K.Negl a ∧ Ev (0 ≤ a) ∧ Ev (FiniteChains G n a)
  unique : ∃ n : ℕ, ∀ a : ℋ ℝ, K.Negl a → Ev (UniqueChains G n a)
  linear {g : ℋ TenF} (h : (workV 20).Null (g-G)) : ∃ n₀ : ℕ, ∀ n ≥ n₀, Ev (ExactBound n g)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer
