module
public import OAI.NumberTheory.BSD.C11.B.Biform

/-!
# Quaternionic mixed entry
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.QHerm

variable {ι : Type*} [Fintype ι]

def mix (A : QHerm ι) (x y : QCol ι) : ℍ := (xᴴ * A.m * y) () ()

variable (A B : QHerm ι) (x y z : QCol ι)

lemma mix_self : A.mix x x = (A.eval x : ℍ) :=
  (coe_eval ..).symm

lemma star_mix : star (A.mix x y) = A.mix y x := by
  change (xᴴ * A.m * y)ᴴ () () = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, herm,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc]
  rfl

lemma re_mix : (A.mix x y).re = ⟪x, A.m * y⟫ := by
  rw [Matrix.inner_eq_qtr', ← Matrix.mul_assoc, Matrix.qtr_sum_diag, Fintype.sum_unique]
  rfl

lemma norm_mix : ‖A.mix x y‖ = ‖xᴴ * A.m * y‖ := by
  rw [Matrix.frobenius_norm_def]
  simp only [Fintype.sum_unique, Real.rpow_two]
  exact (Real.sqrt_sq (norm_nonneg (mix A x y))).symm.trans (Real.sqrt_eq_rpow _)

lemma mix_eq_sum : A.mix x y = ∑ i, ∑ j, star (x i ()) * A i j * y j () := by
  rw [mix, Matrix.mul_assoc, Matrix.mul_apply]
  simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]

@[simp] lemma mix_zero :
    mix 0 x y = 0 := by
  simp [mix]

lemma mix_neg :
    mix (- A) x y = - mix A x y := by
  simp [mix]

lemma mix_add :
    mix (A + B) x y = mix A x y + mix B x y := by
  simp [mix, Matrix.add_mul, Matrix.mul_add]

lemma mix_sub :
    mix (A - B) x y = mix A x y - mix B x y := by
  simp [mix, Matrix.sub_mul, Matrix.mul_sub]

lemma mix_smul (r : ℝ) :
    mix (r • A) x y = r • mix A x y := by
  simp [mix]

@[simp] lemma mix_zero_left :
    mix A 0 y = 0 := by
  simp [mix]

lemma mix_neg_left :
    mix A (- x) y = - mix A x y := by
  simp [mix]

lemma mix_add_left :
    mix A (x + z) y = mix A x y + mix A z y := by
  simp [mix, Matrix.add_mul]

lemma mix_sub_left :
    mix A (x - z) y = mix A x y - mix A z y := by
  simp [mix, Matrix.sub_mul]

lemma mix_smul_left (r : ℝ) :
    mix A (r • x) y = r • mix A x y := by
  simp [mix]

@[simp] lemma mix_zero_right :
    mix A x 0 = 0 := by
  simp [mix]

lemma mix_neg_right :
    mix A x (- y) = - mix A x y := by
  simp [mix]

lemma mix_add_right :
    mix A x (y + z) = mix A x y + mix A x z := by
  simp [mix, Matrix.mul_add]

lemma mix_sub_right :
    mix A x (y - z) = mix A x y - mix A x z := by
  simp [mix, Matrix.mul_sub]

lemma mix_smul_right (r : ℝ) :
    mix A x (r • y) = r • mix A x y := by
  simp [mix]

def mixLinear (x y : QCol ι) : QHerm ι →ₗ[ℝ] ℍ where
  toFun A := mix A x y
  map_add' _ _ := mix_add ..
  map_smul' _ _ := mix_smul ..

@[simp] lemma mixLinear_apply : mixLinear x y A = mix A x y := rfl

lemma mix_sum {α : Type*} (s : Finset α) (f : α → QHerm ι) :
    mix (∑ a ∈ s, f a) x y = ∑ a ∈ s, mix (f a) x y := map_sum (mixLinear x y) ..

def mixBilin (A : QHerm ι) : QCol ι →ₗ[ℝ] QCol ι →ₗ[ℝ] ℍ :=
  LinearMap.mk₂ ℝ (mix A)
    (fun _ _ _ => mix_add_left ..)
    (fun _ _ _ => mix_smul_left ..)
    (fun _ _ _ => mix_add_right ..)
    (fun _ _ _ => mix_smul_right ..)

@[simp] lemma mixBilin_apply : mixBilin A x y = mix A x y := rfl

lemma mix_cong {κ : Type*} [Fintype κ] (P : Matrix κ ι ℍ) (x y : QCol κ) :
    (A.cong P).mix x y = A.mix (Pᴴ * x) (Pᴴ * y) := by
  simp [mix, Matrix.mul_assoc]

lemma norm_mix_swap : ‖A.mix x y‖ = ‖A.mix y x‖ := by
  rw [← star_mix A y, norm_star]

lemma mixed_pair : ⟪rankOne x, (rankOne y).cong A.m⟫ = ‖A.mix x y‖ ^ 2 := by
  rw [norm_mix, C10.mixed_rankOne]

lemma mix_blocks {κ α : Type*} [Fintype κ] [Fintype α] [DecidableEq κ]
    (e : ι ≃ κ × α) (A : κ → QHerm α) (x y : QCol ι) :
    (blocks e A).mix x y = ∑ i,
      (A i).mix
        (x.submatrix (fun a => e.symm (i,a)) id)
        (y.submatrix (fun a => e.symm (i,a)) id) := by
  rw [mix_eq_sum, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mix_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [blocks_symm_apply, mul_ite, ite_mul, mul_zero, zero_mul]
  simp

end OAI.NumberTheory.BSD.QHerm
