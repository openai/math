module

public import OAI.NumberTheory.BSD.C07.Collision.Spec
public import OAI.NumberTheory.BSD.C07.Cross.Spec
public import OAI.NumberTheory.BSD.C08.Diag.Def

public section
namespace OAI.NumberTheory.BSD

open scoped Quaternion

class CollisionRule : Prop where
  /-- The kernel cost on a full restriction family with phase masks
  satisfies our two-shift collision estimate. -/
  collision {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {x : RDiag A pr} {G : PhaseGroup}
    {R : Rot V G} {M : Masks x G}
    (h : M.Good R) (full : x.Full V) (hr : 0 < x.rho)
    (tr : Nat.Primes → ℝ)
    (trace : ∀ (p : pr) e, 2 * Real.sqrt p.val.val * (R.h p e : ℍ).re = tr p) :
    M.kernel.cost.Collision tr

namespace Masks.Good
export CollisionRule (collision)
end Masks.Good

end OAI.NumberTheory.BSD
