module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wings
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.ContinueAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.SeamAPI

/-!
# Spatial evolution, normalized theorem

The two-wing estimate, after making a sufficiently large but fixed choice
of aperture cutoff `A`. Now bounds expressed directly in the unscaled
coordinates on the compact incoming band can imply scaled bounds there
(the constants may depend on `A`).

Input includes a critical profile in both gauges. A solution is produced
on each wing and estimates are available also for pairs; in particular
the operator used on one input is independent of a witnessing pair,
sizes, and bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open Filter SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Data to send through spatial infinity. -/
structure Sent where
  seed : Seed
  crit : Crit

structure Sent.Ok (A : ℝ) (s : Sent) : Prop where
  seed : Seed.Ok .past A s.seed
  good : s.crit.Good
  flip : Crit.Flip s.seed.crit s.crit

/-- Record the specific seam recipe used, with safety margins. -/
structure Wings.Back (R : SeamTheory) (A : ℝ) (a : V 3) (W : Wings) : Prop where
  robust : @SeamTheory.robust R A a (W.raw .past)
  collar (p) : Wing.future.band A p →
    W.raw .future p.ap = (@SeamTheory.recipe R).collar a (W.raw .past) p.ap
  seam : W.seam = (@SeamTheory.recipe R).transition a (W.raw .past)

class NormalTheory : Prop where
  solve (k : ℕ) : ∀ᶠ (A : ℝ) in atTop,
    ∃ K, k ≤ K ∧ ∃ (F : V 3 → Sent → Wings) (R : SeamTheory),
      ∀ {a : Hy (V 3)} {d α : Hy ℝ}, BaseRegime a d α →
      ∀ {s : Hy (Bool → Sent)},
      Ev (∀ i, Sent.Ok A (s i)) →
      Estimate.O α (seedCost .past A a d K (fun i => (s i).seed)) →
      Estimate.O α (critCost d K (fun i => (s i).crit)) →
      Ev (∀ i, Wings.Ok A (F a (s i))) ∧
      Ev (∀ i, Wings.Back R A a (F a (s i))) ∧
      Ev (∀ i, Extends .past A (s i).seed ((F a (s i)).raw .past)) ∧
      Estimate.O α (interiorCost .past (Wing.past.domain A) a d k
        (fun i => (s i).seed.crit) (fun i => (F a (s i)).raw .past)) ∧
      Estimate.O α (interiorCost .future (Wing.future.domain A) (-a) d k
        (fun i => (s i).crit) (fun i => (F a (s i)).raw .future)) ∧
      Estimate.O α (seamCost A a d k (fun i => (F a (s i)).seam))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
