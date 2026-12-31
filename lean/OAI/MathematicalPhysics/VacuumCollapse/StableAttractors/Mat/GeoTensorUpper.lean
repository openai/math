module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase

/-!
# Symmetric completion

Useful for restoring symmetry after approximation, say, without
increasing the sup norm.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat

set_option autoImplicit false

variable {d : ℕ}

/-- Keep the upper triangle (including diagonal), fill in by symmetry. -/
def mirror : Mat d →L[ℝ] Mat d :=
  .pi fun i => .pi fun j => (.proj (max i j)) ∘L (.proj (min i j))

lemma mirror_apply (A : Mat d) (i j) :
    mirror A i j = A (min i j) (max i j) := rfl

lemma mirror_symm (A : Mat d) : (mirror A).Symm := by
  intro i j
  rw [mirror_apply, mirror_apply, min_comm, max_comm]

lemma mirror_eq {A : Mat d} (h : A.Symm) : mirror A = A := by
  ext i j
  rw [mirror_apply]
  rcases le_total i j with l | l
  · rw [min_eq_left l, max_eq_right l]
  · rw [min_eq_right l, max_eq_left l, h]

lemma norm_mirror_le (d : ℕ) : ‖@mirror d‖ ≤ 1 := by
  refine mirror.opNorm_le_bound zero_le_one (fun A => ?_)
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
      (norm_le_pi_norm (A (min i j)) (max i j)).trans (norm_le_pi_norm A _)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat
