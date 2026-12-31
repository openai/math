module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionPhaseGL
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.TurnForms
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# Rotation covariance of phase data
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.IsTurn

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.Stat.Rf SmoothBranching.Micro
open SmoothBranching.Stat.Rf.F (root phi size normal raised)

open SmoothBranching

variable {R : Mat 3 3} (h : IsTurn R)
include h

lemma pull_block_eta : pull (eta 4) (block R) = eta 4 := by
  refine bil_ext fun v w => ?_
  rw [bil_pull, ← F.mdot_eq, ← rotate_v4, ← rotate_v4, h.mdot_rotate, F.mdot_eq]

lemma metric_left (m) : F.metric (block R * m) = F.metric m := by
  rw [F.metric, pull_mul, h.pull_block_eta]
  rfl

lemma root_left (m σ ξ) : root (block R * m) σ ξ = root m σ ξ := by
  rw [F.root, h.metric_left]
  rfl

lemma raised_left (m σ ξ) : raised (block R * m) σ ξ = raised m σ ξ := by
  rw [F.raised, h.root_left, h.metric_left]
  rfl

lemma eucl_rotate (ξ : V 3) : eucl (rotate R ξ) = eucl ξ := by
  have e (ξ : V 3) : eucl ξ = √(dot ξ ξ) := by simp [eucl, dot, sum3_eq, pow_two]
  rw [e, h.dot_rotate, ← e]

variable {m : Mat 4 4} (hm : TimeFrame m)
include hm

lemma rotate_root (σ ξ) :
    rotate R (root m σ ξ) = root (rotate R m) σ (rotate R ξ) := by
  have e := root_mul_block hm (B := Rᵀ) (by rw [Matrix.det_transpose, h.2]; exact one_ne_zero) σ ξ
  rw [rotate_mat4, mul_assoc, h.root_left, ← block_transpose, rotate_v3]
  simpa only [F.pull₁_eq, block_transpose, Matrix.transpose_transpose, rotate_v4] using e.symm

lemma phi_rotate (σ ξ) : phi (rotate R m) σ (rotate R ξ) = phi m σ ξ := by
  rw [F.phi, ← h.rotate_root hm, rotate_four_zero]
  rfl

lemma size_rotate (σ ξ) : size (rotate R m) σ (rotate R ξ) = size m σ ξ := by
  rw [F.size, ← h.rotate_root hm, ← h.rotate_mat4_inv, ← h.rotate_pull₁, rotate_four_zero]
  rfl

lemma rotate_normal (σ ξ) :
    rotate R (normal m σ ξ) = normal (rotate R m) σ (rotate R ξ) := by
  simp only [F.normal, h.size_rotate hm, ← h.rotate_root hm, ← h.rotate_mat4_inv,
    ← h.rotate_pull₁, tail_rotate, map_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.IsTurn
