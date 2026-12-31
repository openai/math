module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Defs

/-!
# Properties of the radial profile
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set
open scoped ContDiff

lemma isOpen_band : IsOpen band := isOpen_Ioo

variable {p z : V 4} {r : ℝ}

lemma band_lt (hr : r ∈ band) : r < 2 :=
  lt_trans hr.2 (by norm_num)

lemma band_mem_nhds (hz : x z ∈ band) : ∀ᶠ y in nhds z, x y ∈ band :=
  continuous_x.continuousAt.eventually (isOpen_band.mem_nhds hz)

lemma zero_small : ‖(0 : V 4)‖ < 1/100 := by norm_num

@[simp] lemma mass_zero : mass 0 = 1 := by simp [mass]
@[simp] lemma spin_zero : spin 0 = 0 := rfl
@[simp] lemma spinSq_zero : spinSq 0 = 0 := by simp [spinSq]
@[simp] lemma A_zero (r : ℝ) : A 0 r = 1 := by simp [A]
@[simp] lemma D_zero (r : ℝ) : D 0 r = 1 - 2*r := by simp [D]
lemma P_zero (r : ℝ) : P 0 r = r^2 * (1 - 2*r) := by simp [P]

lemma mass_mem (hp : ‖p‖ < 1/100) : mass p ∈ Ioo (99/100) (101/100) := by
  have := (norm_le_pi_norm p 0).trans_lt hp
  rw [Real.norm_eq_abs, abs_lt] at this
  unfold mass
  constructor <;> linarith

lemma mass_pos (hp : ‖p‖ < 1/100) : 0 < mass p :=
  lt_trans (by norm_num) (mass_mem hp).1

lemma spinSq_nonneg (p : V 4) : 0 ≤ spinSq p := by
  unfold spinSq dotProduct
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma spinSq_lt (hp : ‖p‖ < 1/100) : spinSq p < 3/10000 := by
  have h (i : Fin 3) : spin p i * spin p i < 1/10000 := by
    have hi : |spin p i| < 1/100 := (norm_le_pi_norm p i.succ).trans_lt hp
    have := sq_lt_sq' (abs_lt.mp hi).1 (abs_lt.mp hi).2
    linarith
  simp only [spinSq, dotProduct, Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

lemma one_le_A (p : V 4) (r : ℝ) : 1 ≤ A p r :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (spinSq_nonneg _))

lemma A_pos (p : V 4) (r : ℝ) : 0 < A p r :=
  zero_lt_one.trans_le (one_le_A _ _)

lemma D_pos (hp : ‖p‖ < 1/100) (hr : r ≤ 2/5) : 0 < D p r := by
  have : mass p * r ≤ mass p * (2/5) :=
    mul_le_mul_of_nonneg_left hr (mass_pos hp).le
  unfold D
  linarith [(mass_mem hp).2, one_le_A p r]

lemma P_pos (hp : ‖p‖ < 1/100) (hr₁ : 0 < r) (hr₂ : r ≤ 2/5) : 0 < P p r :=
  mul_pos (pow_pos hr₁ _) (D_pos hp hr₂)

lemma P_lt_one (hp : ‖p‖ < 1/100) (hr : r ∈ band) : P p r < 1 := by
  have hr2 : r^2 ≤ (9/10)^2 := sq_le_sq' (by linarith [hr.1]) hr.2.le
  have hD : D p r ≤ 121/100 := by
    have hs := mul_le_mul hr2 (spinSq_lt hp).le (spinSq_nonneg p) (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_left hr.1.le (mass_pos hp).le
    unfold D A
    linarith [(mass_mem hp).2]
  calc
    _ ≤ r^2 * (121/100) := mul_le_mul_of_nonneg_left hD (sq_nonneg _)
    _ < 1 := by linarith

open Real.smoothTransition

lemma blend_mem (r : ℝ) : blend r ∈ Icc (-1) 1 :=
  ⟨neg_le_sub_iff_le_add.mpr ((le_one _).trans (by simpa using nonneg _)),
   sub_le_self _ (nonneg _) |>.trans (le_one _)⟩

lemma blend_far (hr : r ≤ 1/5) : blend r = 1 := by
  rw [blend, one_of_one_le (by linarith), zero_of_nonpos (by linarith), sub_zero]

lemma blend_BL (h₁ : 24/100 ≤ r) (h₂ : r ≤ 36/100) : blend r = 0 := by
  rw [blend, zero_of_nonpos (by linarith), zero_of_nonpos (by linarith), sub_zero]

lemma blend_inner (hr : 38/100 ≤ r) : blend r = -1 := by
  rw [blend, zero_of_nonpos (by linarith), one_of_one_le (by linarith), zero_sub]

lemma s_far (p : V 4) (hr : r ≤ 1/5) : s p r = 1 - P p r := by
  simp [s, blend_far hr]

lemma b_far (p : V 4) (hr : r ≤ 1/5) : b p r = 2 - P p r := by
  simp [b, blend_far hr]

lemma s_BL (p : V 4) (h₁ : 24/100 ≤ r) (h₂ : r ≤ 36/100) : s p r = 0 := by
  simp [s, blend_BL h₁ h₂]

lemma b_BL (p : V 4) (h₁ : 24/100 ≤ r) (h₂ : r ≤ 36/100) : b p r = (P p r)⁻¹ := by
  simp [b, blend_BL h₁ h₂]

lemma s_inner (p : V 4) (hr : 38/100 ≤ r) : s p r = -1 + P p r := by
  rw [s, blend_inner hr]; ring

lemma b_inner (p : V 4) (hr : 38/100 ≤ r) : b p r = 2 - P p r := by
  simp [b, blend_inner hr]

lemma s_nonneg (hp : ‖p‖ < 1/100) (hr : r ∈ band) (h : r ≤ 36/100) : 0 ≤ s p r := by
  refine mul_nonneg ?_ (sub_nonneg.mpr (P_lt_one hp hr).le)
  unfold blend
  rw [zero_of_nonpos (x := 50*r - 18) (by linarith), sub_zero]
  exact nonneg _

lemma s_nonpos (hp : ‖p‖ < 1/100) (hr : r ∈ band) (h : 24/100 ≤ r) : s p r ≤ 0 := by
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (sub_nonneg.mpr (P_lt_one hp hr).le)
  rw [blend, zero_of_nonpos (by linarith)]
  exact sub_nonpos.mpr (nonneg _)

private lemma cases_profile (hp : ‖p‖ < 1/100) (r : ℝ) :
    r < 1/5 ∨ 38/100 < r ∨ 0 < P p r := by
  rcases lt_or_ge r (1/5) with h|h
  · exact .inl h
  right
  rcases lt_or_ge (38/100) r with g|g
  · exact .inl g
  exact .inr (P_pos hp (by linarith) (by linarith))

lemma profile (hp : ‖p‖ < 1/100) (r : ℝ) : s p r ^ 2 + b p r * P p r = 1 := by
  rcases cases_profile hp r with h|h|h
  · rw [s_far p h.le, b_far p h.le]
    ring
  · rw [s_inner p h.le, b_inner p h.le]
    ring
  rw [s, b, add_mul, div_mul_cancel₀ _ h.ne']
  ring

lemma sub_le_b (hp : ‖p‖ < 1/100) (r : ℝ) : 2 - P p r ≤ b p r := by
  rcases cases_profile hp r with h|h|h
  · exact (b_far p h.le).ge
  · exact (b_inner p h.le).ge
  have hb : blend r ^ 2 ≤ 1 := by
    simpa using sq_le_sq' (blend_mem r).1 (blend_mem r).2
  rw [b, ← sub_le_iff_le_add', le_div_iff₀ h]
  linarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (1 - P p r))]

lemma one_lt_b (hp : ‖p‖ < 1/100) (hr : r ∈ band) : 1 < b p r := by
  linarith [sub_le_b hp r, P_lt_one hp hr]

lemma b_pos (hp : ‖p‖ < 1/100) (hr : r ∈ band) : 0 < b p r :=
  zero_lt_one.trans (one_lt_b hp hr)

/-! ## Regularity -/

lemma contDiff_mass : ContDiff ℝ ∞ mass :=
  contDiff_const.add (contDiff_apply ℝ ℝ 0)

lemma contDiff_spin : ContDiff ℝ ∞ spin := contDiff_sp

lemma contDiff_spinSq : ContDiff ℝ ∞ spinSq := by
  unfold spinSq dotProduct
  have hi (i : Fin 3) := (contDiff_pi.mp contDiff_spin i)
  exact ContDiff.sum fun i _ => (hi i).mul (hi i)

lemma contDiff_A_joint : ContDiff ℝ ∞ (Function.uncurry A) :=
  contDiff_const.add ((contDiff_snd.pow 2).mul (contDiff_spinSq.comp contDiff_fst))

lemma contDiff_D_joint : ContDiff ℝ ∞ (Function.uncurry D) :=
  contDiff_A_joint.sub ((contDiff_const.mul (contDiff_mass.comp contDiff_fst)).mul contDiff_snd)

lemma contDiff_P_joint : ContDiff ℝ ∞ (Function.uncurry P) :=
  (contDiff_snd.pow 2).mul contDiff_D_joint

lemma contDiff_blend : ContDiff ℝ ∞ blend :=
  (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))).sub
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))

lemma contDiff_s_joint : ContDiff ℝ ∞ (Function.uncurry s) :=
  (contDiff_blend.comp contDiff_snd).mul (contDiff_const.sub contDiff_P_joint)

lemma contDiffAt_b_joint (hp : ‖p‖ < 1/100) (r : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry b) (p,r) := by
  have hP : ContDiffAt ℝ ∞ (Function.uncurry P) (p,r) := contDiff_P_joint.contDiffAt
  have h₂ := (contDiffAt_const (c := 2)).sub hP
  have hc : ContinuousAt Prod.snd (p,r) := continuous_snd.continuousAt
  rcases cases_profile hp r with h|h|h
  · refine h₂.congr_of_eventuallyEq ?_
    exact (hc.eventually (ge_mem_nhds h)).mono fun _ => b_far _
  · refine h₂.congr_of_eventuallyEq ?_
    exact (hc.eventually (le_mem_nhds h)).mono fun _ => b_inner _
  have hb : ContDiffAt ℝ ∞ (fun u => blend u.2 ^ 2) (p,r) :=
    ((contDiff_blend.comp contDiff_snd).pow 2).contDiffAt
  exact (hb.mul h₂).add (((contDiffAt_const (c := 1)).sub hb).div hP h.ne')

lemma contDiff_s (p : V 4) : ContDiff ℝ ∞ (s p) :=
  contDiff_s_joint.comp ((contDiff_const (c := p)).prodMk contDiff_id)

lemma contDiff_b (hp : ‖p‖ < 1/100) : ContDiff ℝ ∞ (b p) :=
  contDiff_iff_contDiffAt.mpr fun r =>
    (contDiffAt_b_joint hp r).comp r
      ((contDiffAt_const (c := p)).prodMk contDiffAt_id)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
