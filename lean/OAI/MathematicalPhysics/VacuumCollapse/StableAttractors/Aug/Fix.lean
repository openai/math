module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Poly

/-!
# Polynomial correction: pin and uniqueness classes

These conditions use ambient states, always including finite slots.
For stability we ask for a pin excluding almost-kernel vectors
on a disk. The polynomial nature of the condition
is crucial, to recover stability even after making a negligible
correction in the forcing.

See [V] L7, M7.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set
open Source (Config)

variable {c : Config}

/-- Lower bound on I − w A, |w| ≤ 1. -/
def Pin (K : Scale) (p : ℋ (Play c)) : Prop :=
  ∃ M : ℋ ℝ, K.Modt M ∧ Ev (∀ w : ℂ, ‖w‖ ≤ 1 →
    ∀ x : Space c (work c), ‖x‖ ≤ M * ‖x - w • p.mono (work c) x‖)

/-- Nearby target feed. -/
structure Retune (K : Scale) (p : ℋ (Play c)) (u : ℋ (Feed ℝ)) : Prop where
  valid : Ev (Source.Valid u.profile)
  echo : Ev (Cyl.Periodic u.force p.L)
  speed : Ev (u.speed = p.feed.speed)
  small : ∃ (B : Set (X 3)) (r : ℋ ℝ), Box B ∧ K.Negl r ∧
    Ev (Feed.Bound c B (forceReg c) r (u - p.feed))

/-- Eligibility and nearness class. -/
structure Edited (K : Scale) (p : ℋ (Play c)) (u : ℋ (Feed ℝ)) (q : ℋ (Play c)) : Prop where
  stage : Ev (q.toStage = p.toStage)
  feed : Ev (q.feed = u)
  candidate : Ev q.Candidate
  close : K.Negl (p.delta q)

/-- Conclusions of correction. -/
structure Corrected (K : Scale) (s : Stage) (p : ℋ (Play c))
    (u : ℋ (Feed ℝ)) (q : ℋ (Play c)) : Prop extends Edited K p u q where
  host : PolyHost K s q
  stable : Ev q.Stable
  state (t : ℋ ℝ) : K.Negl ((level c).norm ((high c - 1 : ℕ) : ℝ) (q.state t - p.state t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
