module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Secant
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Normal

/-!
# Secant upgrade

A criterion for `Nice`. Hypotheses are in the ultrapower with infinitesimal
cost; we upgrade to standard secant continuity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open SmoothBranching.Ultra
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

def TwinSolver (R : SeamTheory) (n k : ℕ) (A : ℝ) (F : V 3 → Chest → Wings) : Prop :=
  ∀ {a : Hy (V 3)} {d α : Hy ℝ}, BaseRegime a d α → ∀ {c : Hy (Bool → Chest)},
    Ev (Enter n A a d α c) →
    Ev (∀ i, Wings.Fits A (c i) (F a (c i))) ∧
    Ev (∀ i, Wings.Back R A a (F a (c i))) ∧
    ∃ H K : Hy (Bool → Crit),
      Estimate.O α (critCost d k H) ∧ Estimate.O α (critCost d k K) ∧
      Estimate.O α (interiorCost .past (Wing.past.domain A) a d k
        H (fun i => (F a (c i)).raw .past)) ∧
      Estimate.O α (interiorCost .future (Wing.future.domain A) (-a) d k
        K (fun i => (F a (c i)).raw .future))

class NiceProvider : Prop where
  nice : ∀ {R n k A F}, 3 ≤ A → 16 ≤ k → TwinSolver R n k A F → Nice n A F

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
