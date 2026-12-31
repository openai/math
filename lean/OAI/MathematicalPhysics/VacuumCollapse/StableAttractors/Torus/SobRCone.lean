module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRBasic

/-!
# Cone cover geometry and cost API
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open Set

variable {d : ℕ}

namespace Stub

lemma size_pos (a : Stub d) : 0 < a.size :=
  add_pos_of_nonneg_of_pos (norm_nonneg _) a.pos

lemma r_le_size (a : Stub d) : a.r ≤ a.size :=
  le_add_of_nonneg_left (norm_nonneg _)

lemma norm_le_size (a : Stub d) : ‖a.v‖ ≤ a.size :=
  le_add_of_nonneg_right a.pos.le

lemma ball_subset_shifts (a : Stub d) :
    Metric.closedBall a.v a.r ⊆ a.shifts :=
  fun z h => ⟨1, ⟨one_pos, le_rfl⟩, z, h, (one_smul _ _).symm⟩

lemma bound_shift (a : Stub d) {z} (hz : z ∈ a.shifts) : ‖z‖ ≤ a.size := by
  rcases hz with ⟨t, ht, w, hw, rfl⟩
  rw [norm_smul, Real.norm_of_nonneg ht.1.le]
  calc
    _ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
    _ ≤ ‖a.v‖ + dist a.v w := by
      rw [← dist_zero_left, ← dist_zero_left a.v]
      exact dist_triangle _ _ _
    _ ≤ _ := add_le_add le_rfl (by rwa [dist_comm])

@[simp] lemma neg_size (a : Stub d) : (-a).size = a.size :=
  show ‖-a.v‖ + _ = _ by rw [norm_neg]; rfl

lemma neg_shift (a : Stub d) {z} (hz : z ∈ (-a).shifts) : -z ∈ a.shifts := by
  rcases hz with ⟨t, ht, w, hw, rfl⟩
  exact ⟨t, ht, -w, by rw [← dist_neg_neg, neg_neg]; exact hw, (smul_neg ..).symm⟩

end Stub

namespace ConeCover

variable {c : ConeCover d} {s : Set (X d)}

/-- Loss bound used for extension. -/
def loss (c : ConeCover d) (k : ℕ) : ℝ :=
  c.cost (k + d + 10) ^ (1000 * (k + d + 10))

@[simp] lemma cost_neg (c : ConeCover d) (k : ℕ) : (-c).cost k = c.cost k := rfl
@[simp] lemma loss_neg (c : ConeCover d) (k : ℕ) : (-c).loss k = c.loss k := rfl

theorem Valid.add_shift (h : c.Valid s) (i : Fin c.N) {x} (hx : x ∈ closure (cell s))
    (hx' : x ∈ tsupport (c.weight i)) {z} (hz : z ∈ (c.stub i).shifts) :
    x + z ∈ cell s := by
  have hp := (c.stub i).size_pos
  refine h i x hx' x (x + z) ?_ ?_ hx ?_
  · rw [dist_self]; positivity
  · rw [dist_eq_norm, add_sub_cancel_left]
    exact ((c.stub i).bound_shift hz).trans (le_mul_of_one_le_left hp.le (by norm_num))
  · rwa [add_sub_cancel_left]

theorem valid_univ (c : ConeCover d) : c.Valid univ :=
  fun _ _ _ _ _ _ _ _ _ => ⟨0, by rw [interior_univ]; exact mem_univ _⟩

end ConeCover

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
