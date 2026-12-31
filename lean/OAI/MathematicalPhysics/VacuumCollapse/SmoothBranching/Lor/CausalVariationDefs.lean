module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSurfaceDefs

/-!
# Weakly trapped surfaces (Ga1.3)

We allow immersions, and ask both future null expansions to be nonpositive.
No global choice of null normals (or normalization) is needed.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

open Set
open scoped Matrix

variable {M : Mfd 4} (g : Lor M)

/-- A compact immersed weakly future trapped spacelike 2-surface
(without boundary) in `U`. The positive definiteness of the induced metric
includes the immersion condition. Use in a sufficiently regular physical
metric on an open `U`. -/
structure WeakTrap (U : Set M) (P : Mfd 2) (i : P → M) : Prop where
  nonempty : Nonempty P
  compact : IsCompact (univ : Set P)
  reg : Reg P 2
  cd : Cd P M 2 i
  mem : ∀ p, i p ∈ U
  spacelike : ∀ p, (g.first P i p).PosDef
  /-- At each point, in every future null normal direction, expansion ≤ 0. -/
  trap : ∀ p k, g.causal (i p) k → k ≠ 0 → bil (g.mat (i p)) k k = 0 →
    (∀ v, bil (g.mat (i p)) k (jac P M i p *ᵥ v) = 0) →
    ((g.first P i p)⁻¹ * g.second P i p k).trace ≤ 0

/-- There is no compact immersed C² weakly future trapped spacelike
two-surface without boundary in `U`. -/
def NoWeakTrap (U : Set M) : Prop :=
  ¬ ∃ P i, g.WeakTrap U P i

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
