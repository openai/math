module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase

/-!
# Labels for a finite family of disjoint strips

For the enclosure argument (§21), parameterize disjoint strips on
a suitable slice, using a longitudinal parameter and two angular
parameters. Each runs to spatial infinity as the longitudinal
parameter tends to `−∞`. The marks (starts) are the finite ends.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set

structure Bands (N : ℕ) where
  t : Fin N → ℝ
  a : Fin N → V 2
  r : ℝ

namespace Bands
open SmoothBranching.Extensions

variable {N : ℕ} (s : Bands N)

def disk (i : Fin N) : Set (V 2) := Metric.closedBall (s.a i) s.r

def domain : Set (V 3) := {p | ∃ i, p 0 ≤ s.t i ∧ sp p ∈ s.disk i}

def marks : Set (V 3) := {p | ∃ i, p 0 = s.t i ∧ sp p ∈ s.disk i}

structure Ok : Prop where
  pos : 0 < s.r
  disjoint : Pairwise fun i j => Disjoint (s.disk i) (s.disk j)

lemma marks_subset : s.marks ⊆ s.domain := by
  rintro p ⟨i,h,h'⟩
  exact ⟨i,h.le,h'⟩

lemma isClosed_domain : IsClosed s.domain := by
  unfold domain
  rw [ofPred_exists]
  exact isClosed_iUnion_of_finite fun _ =>
    (isClosed_le (continuous_apply _) continuous_const).inter
      (Metric.isClosed_closedBall.preimage continuous_sp)

lemma isCompact_marks : IsCompact s.marks := by
  unfold marks
  rw [ofPred_exists]
  refine isCompact_iUnion fun i => ?_
  suffices IsCompact (tx (s.t i) '' s.disk i) by
    convert this using 1
    ext p
    constructor
    · rintro ⟨he, h⟩
      exact ⟨_, h, by rw [← he, tx_sp]⟩
    · rintro ⟨z, hz, rfl⟩
      simp [hz]
  exact (isCompact_closedBall _ _).image (continuous_const.tx continuous_id)

end Bands

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut
