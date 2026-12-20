module
public import OAI.NumberTheory.BSD.RADCOM.ST.Z

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Function Filter Topology Set
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

namespace Z
variable {G : QGroup}

lemma isProperMap_t : IsProperMap (t : Z G → ℝ) :=
  isProperMap_fst_of_compactSpace.comp equivProd.toHomeomorph.isProperMap

lemma isCompact_t {S : Set ℝ} (h : IsCompact S) :
    IsCompact ({z | z.t ∈ S} : Set (Z G)) :=
  isProperMap_t.isCompact_preimage h

lemma isOpenMap_t : IsOpenMap (t : Z G → ℝ) :=
  isOpenMap_fst.comp equivProd.toHomeomorph.isOpenMap

lemma isometry_tau : Isometry (tau : ℝ → Z G) :=
  Isometry.of_dist_eq fun x y => by simp [dist_eq]

lemma tau_comm (r : ℝ) (z : Z G) : tau r * z = z * tau r := by
  ext <;> simp [add_comm]

@[simp] lemma tau_add (r s : ℝ) : (tau (r + s) : Z G) = tau r * tau s := by
  ext <;> simp

@[simp] lemma tau_zero : (tau 0 : Z G) = 1 := rfl

@[simp] lemma tau_neg (r : ℝ) : (tau (-r) : Z G) = (tau r)⁻¹ := by
  ext <;> simp

lemma tau_sub (r s : ℝ) : (tau (r - s) : Z G) = tau r / tau s := by
  rw [sub_eq_add_neg, tau_add, tau_neg, div_eq_mul_inv]

lemma R_pos (z : Z G) : 0 < z.R := Real.exp_pos _

lemma R_ne_zero (z : Z G) : z.R ≠ 0 := z.R_pos.ne'

@[simp] lemma log_R (z : Z G) : Real.log z.R = z.t := Real.log_exp _

@[simp] lemma R_one : (1 : Z G).R = 1 := Real.exp_zero

@[simp] lemma R_mul (z w : Z G) : (z*w).R = z.R * w.R := Real.exp_add ..

@[simp] lemma R_inv (z : Z G) : z⁻¹.R = z.R⁻¹ := Real.exp_neg ..

@[simp] lemma R_div (z w : Z G) : (z/w).R = z.R / w.R := Real.exp_sub ..

lemma R_tau (r : ℝ) : (tau r : Z G).R = Real.exp r := rfl

@[simp] lemma s_one : (1 : Z G).s = 1 := by simp [s]

@[simp] lemma s_mul (z w : Z G) : (z*w).s = z.s * w.s := by
  simp [s, add_div, Real.exp_add, mul_smul]
  exact smul_comm ..

@[simp] lemma s_inv (z : Z G) : z⁻¹.s = z.s⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← s_mul, inv_mul_cancel, s_one])

@[simp] lemma s_div (z w : Z G) : (z/w).s = z.s / w.s := by
  rw [div_eq_mul_inv, s_mul, s_inv, div_eq_mul_inv]

lemma s_tau (r : ℝ) : (tau r : Z G).s = Real.exp (r/2) := by
  simp [s, Algebra.smul_def]

lemma norm_s (z : Z G) : ‖z.s‖ = Real.exp (z.t / 2) := by
  simp [s, norm_smul, Real.norm_eq_abs]

lemma norm_s_eq_sqrt (z : Z G) : ‖z.s‖ = Real.sqrt z.R :=
  (norm_s z).trans (Real.exp_half _)

@[simp] lemma norm_s_sq (z : Z G) : ‖z.s‖ ^ 2 = z.R := by
  rw [norm_s_eq_sqrt, Real.sq_sqrt z.R_pos.le]

lemma normSq_s (z : Z G) : Quaternion.normSq z.s = z.R := by
  rw [Quaternion.normSq_eq_norm_mul_self, ← sq, norm_s_sq]

lemma s_ne_zero (z : Z G) : z.s ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_s]; positivity)

lemma injective_s : Injective (s : Z G → ℍ) := by
  intro z w h
  have ht : z.t = w.t := by rw [← log_R, ← norm_s_sq, h, norm_s_sq, log_R]
  refine Z.ext ht (Subtype.ext ?_)
  rw [s,s,ht] at h
  exact smul_right_injective _ (Real.exp_ne_zero _) h

end Z

end OAI.NumberTheory.BSD.RADCOM
