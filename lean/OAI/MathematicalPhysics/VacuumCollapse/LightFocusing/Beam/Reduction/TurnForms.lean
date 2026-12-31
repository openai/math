module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Frame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.FormPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanTransformPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Rotation lemmas for forms
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.CEFE

open Matrix SmoothBranching.CEFE.FormCalc

variable (R : Mat 3 3)
variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Turns E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Turns F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Turns G]

lemma rotate_transpose4 (m : Mat 4 4) :
    rotate R mᵀ = (rotate R m)ᵀ := by simp [rotate_mat4, mul_assoc]

lemma rotate_colegs (m : Mat 4 4) :
    rotate R (colegs m) = colegs (rotate R m) :=
  rotate_transpose4 ..

lemma rotate_legsMat (e : Frm (V 4)) :
    rotate R (legsMat e) = legsMat (rotate R e) :=
  rotate_transpose4 ..

lemma rotate₁ (x : Frm E) :
    rotate R x = pull₁ (block R)ᵀ (fun i => rotate R (x i)) := by
  rw [rotate_push, pull₁, transpose_transpose]

lemma rotate_sp (x : Sp3 E) :
    rotate R x = spPull Rᵀ (fun i => rotate R (x i)) := by
  funext i
  rw [rotate_three, sum3_eq]
  rfl

lemma rotate_long3 (n) (x : E) :
    rotate R (long3 n x) = long3 (rotate R n) (rotate R x) := by
  funext i
  simp only [rotate_three, long3, sum3_eq, map_smul, rotate_real, Finset.sum_smul, smul_eq_mul,
    mul_smul]

lemma rotate_map_sp {f g : E → F} (hg : IsLinearMap ℝ g)
    (h : ∀ x, rotate R (f x) = g (rotate R x)) (x : Sp3 E) :
    rotate R (fun i => f (x i)) = fun i => g (rotate R x i) := by
  funext i
  simp only [rotate_three, h, sum3, hg.map_add, hg.map_smul]

lemma rotate_map {f g : E → F} (hg : IsLinearMap ℝ g)
    (h : ∀ x, rotate R (f x) = g (rotate R x)) (x : Frm E) :
    rotate R (fun i => f (x i)) = fun i => g (rotate R x i) := by
  funext i
  simp only [rotate_four, h, sum4, hg.map_add, hg.map_smul]

namespace IsTurn
open scoped SmoothBranching.PolyFamily

variable {R} (h : IsTurn R)
include h

lemma det_blockt : (block R)ᵀ.det = 1 :=
  (det_transpose _).trans ((block_det _).trans h.2)

lemma block_conj (P : Mat 4 4) :
    (block R)ᵀ * rotate R P = P * (block R)ᵀ := by
  rw [rotate_mat4, ← mul_assoc, ← mul_assoc, h.block_left, one_mul]

lemma rotate₂ (x : Two E) :
    rotate R x = pull₂ (block R)ᵀ (map₂ (rotate R) x) := by
  rw [← block_transpose]
  apply Prod.ext
  · rw [pull₂_block_mix]
    exact rotate_sp ..
  · rw [pull₂_block_sp, h.transpose.adjugate, transpose_transpose]
    exact rotate_sp ..

lemma rotate₃ (x : Tri E) :
    rotate R x = pull₃ (block R)ᵀ (fun i => rotate R (x i)) := by
  rw [rotate_push, pull₃_inv_formula _ (by rw [h.det_blockt]; exact one_ne_zero),
    h.det_blockt, one_smul, Matrix.inv_eq_left_inv h.block_right]

lemma rotate_pull₁ (P) (x : Frm E) :
    rotate R (pull₁ P x) = pull₁ (rotate R P) (rotate R x) := by
  rw [rotate₁ R, rotate₁ R x, Cov.pull₁_map _ (rotate R).isLinear, ← pull₁_mul, ← pull₁_mul, h.block_conj]

lemma rotate_pull₃ (P) (x : Tri E) :
    rotate R (pull₃ P x) = pull₃ (rotate R P) (rotate R x) := by
  rw [h.rotate₃, h.rotate₃ x, Cov.pull₃_map _ (rotate R).isLinear, ← pull₃_mul, ← pull₃_mul, h.block_conj]

lemma rotate_push_eq (P) (x : Frm E) :
    rotate R (push P x) = push (rotate R P) (rotate R x) := by
  simpa only [pull₁, rotate_transpose4, transpose_transpose] using h.rotate_pull₁ Pᵀ x

section
variable {b : E → F → G} (hb : IsBilinearMap ℝ b)
    (he : ∀ x y, rotate R (b x y) = b (rotate R x) (rotate R y))

include hb he

lemma rotate_w11 (x y) :
    rotate R (w11 b x y) = w11 b (rotate R x) (rotate R y) := by
  rw [h.rotate₂, rotate₁ R x, rotate₁ R y, w11_pull _ hb]
  refine congrArg _ (Two.ext fun i j => ?_)
  rw [get_map₂_linear, get_w11, get_w11, map_sub, he, he]

lemma rotate_w12 (x y) :
    rotate R (w12 b x y) = w12 b (rotate R x) (rotate R y) := by
  rw [h.rotate₃, rotate₁ R x, h.rotate₂ y, w12_pull _ hb]
  unfold w12
  rw [tri_lin (rotate R).isLinear]
  simp only [he, get_map₂_linear]

lemma rotate_w13 (x y) :
    rotate R (w13 b x y) = w13 b (rotate R x) (rotate R y) := by
  rw [rotate₁ R x, h.rotate₃ y, w13_pull _ hb, h.det_blockt, one_smul]
  simp only [w13, sum4, map_add, he]

lemma rotate_w22 (x y) :
    rotate R (w22 b x y) = w22 b (rotate R x) (rotate R y) := by
  rw [h.rotate₂ x, h.rotate₂ y, w22_pull _ hb, h.det_blockt, one_smul]
  simp only [w22, sum3, map_add, he, map₂]

end

lemma rotate_contract4 (k) (x : Frm E) :
    rotate R (contract4 k x) = contract4 (rotate R k) (rotate R x) :=
  h.rotate_w13 (b := (· • ·)) (by poly_fam) (fun _ _ => map_smul ..) k x

lemma rotate_wedgeK (k) (x : Frm E) :
    rotate R (wedgeK k x) = wedgeK (rotate R k) (rotate R x) :=
  h.rotate_w11 (b := (· • ·)) (by poly_fam) (fun _ _ => map_smul ..) k x

lemma rotate_contract3 (n) (x : Sp3 E) :
    rotate R (contract3 n x) = contract3 (rotate R n) (rotate R x) := by
  have e (n : V 3) (x : Sp3 E) :
      contract4 (join 0 n) (join 0 x) = contract3 n x := by
    simp only [contract4, sum4, join_zero, zero_smul, zero_add]
    rfl
  rw [← e, h.rotate_contract4, rotate_join, rotate_join, map_zero, map_zero, e]

lemma rotate_cross3 (n) (x : Sp3 E) :
    rotate R (cross3 n x) = cross3 (rotate R n) (rotate R x) := by
  have e := h.rotate_wedgeK (join 0 n) (join 0 x)
  rw [rotate_join, rotate_join] at e
  exact congrArg Prod.snd e

lemma rotate_hWedge (e r) :
    rotate R (hWedge e r) = hWedge (rotate R e) (rotate R r) := by
  rw [h.rotate₃, rotate₁ R e, h.rotate₂ r, hWedge_pull, hWedge, hWedge,
    tri_lin (rotate R).isLinear]
  simp only [rotate_prod, h.rotate_act, rotate_dual, get_map₂_linear]

end IsTurn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
