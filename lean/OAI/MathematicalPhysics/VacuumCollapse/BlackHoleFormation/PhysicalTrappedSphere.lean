module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSurfaceDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
open scoped Matrix

open SmoothBranching

/-- Embedded spacelike sphere, with both future null expansions strictly negative
(as in `Lor.WeakTrap`, but strict). -/
structure TrappedSphere {M : Mfd 4} (g : Lor M) (U : Set M) (i : sph 2 → M) : Prop where
  cd : Cd (sph 2) M 2 i
  mem : ∀ p, i p ∈ U
  injective : Function.Injective i
  spacelike : ∀ p, (g.first (sph 2) i p).PosDef
  trap : ∀ p k, g.causal (i p) k → k ≠ 0 → bil (g.mat (i p)) k k = 0 →
    (∀ v, bil (g.mat (i p)) k (jac (sph 2) M i p *ᵥ v) = 0) →
    ((g.first (sph 2) i p)⁻¹ * g.second (sph 2) i p k).trace < 0

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
