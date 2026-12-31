module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Coordinates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Turning spatial axes

The physical fibers are built from reals, products and tensoring with
space or spacetime. Use the induced action (`rotate`) on their concrete
coordinate arrays, consistent with CEFE form representations: for
an oriented spatial rotation all of vectors, covectors, spatial Hodge
duals, etc., transform the same way. Our legs are rotated in both their
coordinate and internal indices.

The action is defined also for matrices outside SO(3); equivariance of
operations is only asserted for rotations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.VRing

open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.CEFE

class Turns (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  rotate : Mat 3 3 → E →ₗ[ℝ] E
  rotate_one (x : E) : rotate 1 x = x
  rotate_mul (R S) (x : E) : rotate (R * S) x = rotate R (rotate S x)
  cd_rotate : ContDiff ℝ ∞ (fun x : Mat 3 3 × E => rotate x.1 x.2)

export Turns (rotate rotate_one rotate_mul cd_rotate)

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Turns E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Turns F] (R S : Mat 3 3)

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Mat 3 3} {v : X → E} {x : X}

lemma cd_rot (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => rotate (f x) (v x)) := cd_rotate.comp (hf.prodMk hv)

lemma cda_rot (hf : ContDiffAt ℝ ∞ f x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun x => rotate (f x) (v x)) x :=
  cd_rotate.contDiffAt.comp x (hf.prodMk hv)

end

instance : Turns ℝ where
  rotate _ := LinearMap.id
  rotate_one _ := rfl
  rotate_mul _ _ _ := rfl
  cd_rotate := contDiff_snd

lemma rotate_real (x : ℝ) : rotate R x = x := rfl

instance : Turns (E × F) where
  rotate A := LinearMap.prodMap (rotate A) (rotate A)
  rotate_one _ := Prod.ext (rotate_one _) (rotate_one _)
  rotate_mul _ _ _ := Prod.ext (rotate_mul ..) (rotate_mul ..)
  cd_rotate := (cd_rot contDiff_fst contDiff_snd.fst).prodMk (cd_rot contDiff_fst contDiff_snd.snd)

lemma rotate_prod (x : E × F) :
    rotate R x = (rotate R x.1, rotate R x.2) := rfl

@[instance_reducible] def tensorTurns {n : ℕ} (p : Mat 3 3 → Mat n n)
    (cd : ContDiff ℝ ∞ p) (hp : p 1 = 1) (hm : ∀ A B, p (A * B) = p A * p B)
    (sum : (Fin n → E) → E) (hs : ∀ f, sum f = ∑ i, f i) : Turns (Fin n → E) where
  rotate A := {
    toFun x i := sum fun j => p A i j • rotate A (x j)
    map_add' := by intros; ext; simp [hs, smul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      ext
      simp only [Pi.smul_apply, hs, map_smul, RingHom.id_apply]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm ..
  }
  rotate_one x := by ext; simp [hs, hp, rotate_one, Matrix.one_apply]
  rotate_mul A B x := by
    ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hs, hm, Matrix.mul_apply, Finset.sum_smul,
      rotate_mul, map_sum, map_smul, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm]
  cd_rotate := by
    apply contDiff_pi.mpr
    intro i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hs]
    exact ContDiff.sum fun j _ => ((cd.comp contDiff_fst).matrix_elem i j).smul
      (cd_rot contDiff_fst (contDiff_pi.mp contDiff_snd j))

instance : Turns (Fin 3 → E) :=
  tensorTurns id contDiff_id rfl (fun _ _ => rfl) sum3 sum3_eq

lemma rotate_three (x : Sp3 E) (i) :
    rotate R x i = sum3 fun j => R i j • rotate R (x j) := rfl

lemma rotate_v3 (x : V 3) : rotate R x = R *ᵥ x :=
  funext fun i => sum3_eq (fun j => R i j * x j)

instance : Turns (Fin 4 → E) :=
  tensorTurns block cd_block block_one block_mul sum4 sum4_eq

lemma rotate_four (x : Frm E) (i) :
    rotate R x i = sum4 fun j => block R i j • rotate R (x j) := rfl

lemma rotate_push (x : Frm E) :
    rotate R x = push (block R) (fun i => rotate R (x i)) := rfl

lemma rotate_v4 (x : V 4) : rotate R x = block R *ᵥ x :=
  push_eq_mulVec _ _

lemma rotate_four_zero (x : Frm E) : rotate R x 0 = rotate R (x 0) := by
  simp [rotate_four, sum4_eq, Fin.sum_univ_succ]

lemma tail_rotate (x : Frm E) : tail (rotate R x) = rotate R (tail x) := by
  funext i
  rw [rotate_three, tail, rotate_four, sum4_eq, Fin.sum_univ_succ]
  simp [sum3_eq, tail]

section
variable {X : Type}

lemma tail_join (x : X) (y : Sp3 X) : tail (join x y) = y := by
  ext i; fin_cases i <;> rfl

lemma join_zero (x : X) (y : Sp3 X) : join x y 0 = x := rfl

lemma join_tail (x : Frm X) : join (x 0) (tail x) = x := by
  ext i; fin_cases i <;> rfl

lemma tail_ext {x y : Frm X} (h : x 0 = y 0) (k : tail x = tail y) : x = y := by
  rw [← join_tail x, h, k, join_tail]

end

lemma rotate_join (x : E) (y : Sp3 E) :
    rotate R (join x y) = join (rotate R x) (rotate R y) :=
  tail_ext (by simp [rotate_four_zero, join_zero]) (by simp [tail_rotate, tail_join])

instance : Turns (Mat 3 3) :=
  show Turns (Sp3 (V 3)) from inferInstance

instance : Turns (Mat 4 4) :=
  show Turns (Frm (V 4)) from inferInstance

instance : Turns LorAlg :=
  show Turns (V 3 × V 3) from inferInstance

lemma rotate_lor (x : LorAlg) :
    rotate R x = ((rotate R x.1, rotate R x.2) : LorAlg) := rfl

lemma rotate_of3 (x : Sp3 (V 3)) :
    rotate R (Matrix.of x) = Matrix.of (rotate R x) := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma rotate_mat3 (A : Mat 3 3) : rotate R A = R * A * Rᵀ := by
  rw [mul_assoc]
  ext i j
  change (rotate R (show Sp3 (V 3) from A)) i j = _
  simp only [rotate_three, rotate_real, sum3_eq, Matrix.mul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply]
  simp_rw [mul_comm (R j _) (A _ _)]

set_option backward.isDefEq.respectTransparency.types false in
lemma rotate_mat4 (A : Mat 4 4) :
    rotate R A = block R * A * (block R)ᵀ := by
  rw [mul_assoc]
  ext i j
  change (rotate R (show Frm (V 4) from A)) i j = _
  simp only [rotate_four, rotate_real, sum4_eq, Matrix.mul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply]
  simp_rw [mul_comm (block R j _) (A _ _)]

lemma dot_sum (x y : V 3) : dot x y = x ⬝ᵥ y := sum3_eq _

lemma cross_turn (x y : V 3) :
    cross (rotate R x) (rotate R y) = rotate R.adjugateᵀ (cross x y) := by
  rw [Matrix.adjugate_fin_three]
  vring

lemma rotate_dual (x : LorAlg) :
    rotate R x.dual = (rotate R x).dual := by
  apply Prod.ext
  · exact map_neg (rotate R) x.2
  · rfl

namespace IsTurn

open _root_.Matrix

variable {R} (h : IsTurn R)
include h

lemma block_left : (block R)ᵀ * block R = 1 := by
  rw [← block_transpose, ← block_mul, h.1, block_one]

lemma block_right : block R * (block R)ᵀ = 1 := mul_eq_one_comm.mp h.block_left

lemma adjugate : R.adjugate = Rᵀ := by simpa [inv_def, h.2] using h.inv

lemma dot_rotate (x y : V 3) : dot (rotate R x) (rotate R y) = dot x y := by
  rw [rotate_v3, rotate_v3, dot_sum, dot_sum, dotProduct_mulVec, ← vecMul_transpose,
    vecMul_vecMul, h.1, vecMul_one]

lemma rotate_cross (x y : V 3) :
    rotate R (cross x y) = cross (rotate R x) (rotate R y) := by
  rw [cross_turn, h.adjugate, transpose_transpose]

lemma mdot_rotate (x y : V 4) : mdot (rotate R x) (rotate R y) = mdot x y := by
  simp only [mdot, tail_rotate, rotate_four_zero, rotate_real, h.dot_rotate]

lemma rotate_act (x : LorAlg) (y : V 4) :
    rotate R (x.act y) = (rotate R x).act (rotate R y) := by
  simp only [LorAlg.act, rotate_join, rotate_real, map_add, map_smul, h.rotate_cross,
    rotate_lor, tail_rotate, h.dot_rotate, rotate_four_zero]

set_option backward.isDefEq.respectTransparency.types false in
lemma rotate_br (x y : LorAlg) :
    rotate R (x.br y) = (rotate R x).br (rotate R y) := by
  simp only [LorAlg.br, rotate_lor, map_add, map_sub, h.rotate_cross]

set_option backward.isDefEq.respectTransparency.types false in
lemma rotate_skew (x y : V 4) :
    rotate R (skew x y) = skew (rotate R x) (rotate R y) := by
  simp only [skew, rotate_lor, map_sub, map_smul, h.rotate_cross, tail_rotate,
    rotate_four_zero, rotate_real]

lemma rotate_mat4_inv (x : Mat 4 4) :
    rotate R x⁻¹ = (rotate R x)⁻¹ := by
  rw [rotate_mat4, rotate_mat4, Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc,
    inv_eq_left_inv h.block_right, inv_eq_left_inv h.block_left]

lemma det_rotate_mat4 (x : Mat 4 4) :
    (rotate R x).det = x.det := by
  rw [rotate_mat4, det_mul, det_mul, det_transpose, block_det, h.2, one_mul, mul_one]

end IsTurn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
