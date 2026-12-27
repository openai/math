module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta.Row
import Mathlib.Analysis.Complex.RemovableSingularity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta.Modular

/-!
# Terminal separation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta

open Ell Matrix
open scoped Matrix.Norms.Elementwise MatrixGroups Real UpperHalfPlane

open Topology Filter

/-- Slope-normalized K, determinant even at zero factors. -/
def core (τ : ℍ) (w : V) (z : ℂ) : Mat2 :=
  of fun σ j =>
    if σ = 0 then K τ z w 0 j else dslope (diffRow τ w j) 0 z / D w

def ratio (τ : ℍ) := dslope (O τ) 0

def radius (w : V) : Mat2 := !![1,0; 0,(D w : ℂ)]

theorem det_radius (w) : (radius w).det = D w := by simp [radius,det_fin_two]

theorem ds {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z) : AnalyticAt ℂ (dslope f 0) z :=
  ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn).analyticAt
    Filter.univ_mem

theorem ratio_cont (τ z) : ContinuousAt (ratio τ) z :=
  (ds (f := O τ) (fun _ => (analyticO ..).differentiableAt) _).continuousAt

theorem ratio_cancel (τ z) : z * ratio τ z = O τ z := by
  simpa [O_zero,ratio] using sub_smul_dslope (O τ) 0 z

theorem core_entry (τ w z σ j) : AnalyticAt ℂ (fun ζ => core τ w ζ σ j) z := by
  simp only [core,of_apply]
  split
  · exact K_entry ..
  · exact (ds (diffRow_reg τ w j) _).div_const

theorem core_analytic (τ w z) : AnalyticAt ℂ (core τ w) z :=
  analyticMat (core_entry τ w z)

theorem core_return (τ) {w} (hw : 0 < D w) (z) :
    tri z * radius w * core τ w z = K τ z w := by
  ext σ j
  have h : (D w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  fin_cases σ <;>
    simp [mul_apply,tri,radius,core,Fin.sum_univ_two,mul_assoc,mul_div_cancel₀ _ h]
  have hs := sub_smul_dslope (diffRow τ w j) 0 z
  rw [sub_zero,diffRow_zero,sub_zero,smul_eq_mul] at hs
  rw [hs,diffRow]
  ring

theorem det_core (τ) {w} (hw : 0 < D w) (z) :
    (D w : ℂ) * (core τ w z).det = -(ratio τ z * theta τ ((2:ℝ) • w)) := by
  have h ζ (hne : ζ ≠ 0) :
      (D w : ℂ) * (core τ w ζ).det = -(ratio τ ζ * theta τ ((2:ℝ) • w)) := by
    apply mul_left_cancel₀ hne
    rw [mul_neg,← mul_assoc ζ (ratio ..),ratio_cancel,←det_K,← core_return τ hw,
      det_mul,det_mul,det_radius,show (tri ζ).det = ζ by simp [tri,det_fin_two],
      mul_assoc]
  by_cases hz : z = 0
  · subst z
    have hl : ContinuousAt (fun ζ => (D w : ℂ) * (core τ w ζ).det) 0 :=
      continuousAt_const.mul (by
        simp only [det_fin_two]
        exact (((core_entry ..).mul (core_entry ..)).sub
          ((core_entry ..).mul (core_entry ..))).continuousAt)
    have hr : ContinuousAt (fun ζ => -(ratio τ ζ * theta τ ((2:ℝ) • w))) 0 :=
      ((ratio_cont ..).mul continuousAt_const).neg
    exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] 0)
      hl.continuousWithinAt hr.continuousWithinAt (mem_of_superset self_mem_nhdsWithin h)
  · exact h z hz

theorem mat_mul_bound {A B : Mat2} {a b} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ 2 * (a*b) := by
  have ha0 := (norm_nonneg _).trans ha
  have hb0 := (norm_nonneg _).trans hb
  apply (norm_le_iff (by positivity)).mpr
  intro i j
  have h k : ‖A i k * B k j‖ ≤ a*b := by
    rw [norm_mul]
    exact mul_le_mul ((norm_entry_le_entrywise_sup_norm _).trans ha)
      ((norm_entry_le_entrywise_sup_norm _).trans hb) (norm_nonneg _) ha0
  rw [mul_apply,Fin.sum_univ_two,two_mul]
  exact (norm_add_le ..).trans (add_le_add (h _) (h _))

theorem Both.mul {A B : Mat2} {a b} (ha : Both A a) (hb : Both B b) :
    Both (A * B) (2 * (a*b)) :=
  ⟨ha.isUnit.mul hb.isUnit, mat_mul_bound ha.norm_le hb.norm_le,
    by rw [Matrix.mul_inv_rev,mul_comm a]; exact mat_mul_bound hb.inv_le ha.inv_le⟩

theorem Both.inv {A : Mat2} {a} (ha : Both A a) : Both A⁻¹ a := by
  have h := (isUnit_iff_isUnit_det _).mp ha.isUnit
  exact ⟨(isUnit_iff_isUnit_det _).mpr (by rw [det_nonsing_inv]; simpa using h),
    ha.inv_le, by rw [nonsing_inv_nonsing_inv _ h]; exact ha.norm_le⟩

theorem radius_bound {w} (hw : 0 < D w) : Both (radius w) (1 / D w) := by
  have hn : ‖radius w‖ ≤ 1 := by
    apply (norm_le_iff zero_le_one).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [radius,abs_of_pos hw,D_le]
  simpa using both_div hw (D_le w) hn
    (by rw [det_radius,Complex.norm_real,Real.norm_of_nonneg hw.le,one_mul])

namespace Stock

variable {τ : ℍ} {C : ℝ} (h : Stock τ C)
include h

theorem ratio_lower {z} (hz : ‖z‖ < (C^2)⁻¹) : 1 ≤ C^2 * ‖ratio τ z‖ := by
  have g ζ (hb : ‖ζ‖ < (C^2)⁻¹) (hn : ζ ≠ 0) : 1 ≤ C^2 * ‖ratio τ ζ‖ := by
    have hl := h.toFrame.lower_z hb
    rw [← ratio_cancel,norm_mul,mul_left_comm] at hl
    exact le_of_mul_le_mul_left (by rwa [mul_one]) (norm_pos_iff.mpr hn)
  by_cases hn : z = 0
  · subst z
    apply ge_of_tendsto (x := 𝓝[≠] (0:ℂ))
      (continuousAt_const.mul (ratio_cont ..).norm).continuousWithinAt
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)]
      with ζ hζ hb
    exact g ζ hb hζ
  · exact g z hz hn

theorem core_bound {w z} (hw : 0 < D w) (hz : ‖z‖ < (C^2)⁻¹) :
    Both (core τ w z) (C^4) := by
  have hc := h.toFrame.pos
  rw [pow_succ']
  refine both (one_le_pow₀ h.toFrame.one) ?_ ?_
  · apply (norm_le_iff hc.le).mpr
    intro σ j
    rw [core,of_apply]
    have hz1 := h.toFrame.tiny_one hz
    split
    · exact (norm_entry_le_entrywise_sup_norm _).trans (h.k_bound hz1.le w)
    · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hw.le,div_le_iff₀ hw]
      exact h.slope_bound hz1 w j
  · apply le_of_mul_le_mul_left _ hw
    have hd := congrArg norm (det_core τ hw z)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hw.le,norm_neg,norm_mul] at hd
    rw [mul_left_comm (D w) (C^3),hd,mul_comm (D w) 1]
    exact le_trans (mul_le_mul (h.ratio_lower hz) (h.lower ((2:ℝ) • w)) hw.le (by positivity))
      (le_of_eq (by ring))

theorem small {z : ℂ} (hz : ‖z‖ < (C^9)⁻¹) : ‖z‖ < (C^2)⁻¹ :=
  hz.trans_le (by
   simpa using one_div_le_one_div_of_le (pow_pos h.toFrame.pos 2)
    (pow_le_pow_right₀ h.toFrame.one (show 2 ≤ 9 by decide)))

theorem core0 {w} (hw : 0 < D w) : Both (core τ w 0) (C^4) :=
  h.core_bound hw (by rw [norm_zero]; exact inv_pos.mpr (pow_pos h.toFrame.pos _))

theorem unit {w} (hw : 0 < D w) : IsUnit (core τ w 0).det :=
  (isUnit_iff_isUnit_det _).mp (h.core0 hw).isUnit

theorem det_relative {w} (hw : 0 < D w) (z) :
    ((core τ w 0)⁻¹ * core τ w z).det = ratio τ z / ratio τ 0 := by
  have h0 := det_core τ hw 0
  have hd : (D w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hr : ratio τ 0 ≠ 0 := by
    intro he
    rw [he,zero_mul,neg_zero] at h0
    exact mul_ne_zero hd (h.unit hw).ne_zero h0
  rw [det_mul,det_nonsing_inv,Ring.inverse_eq_inv,← div_eq_inv_mul,
    div_eq_div_iff (h.unit hw).ne_zero hr]
  apply mul_left_cancel₀ hd
  rw [← mul_assoc,det_core τ hw,mul_left_comm (D w : ℂ),h0]
  ring

theorem pow9 (n) (hn : n ≤ 9) : C^n ≤ C^9 := pow_le_pow_right₀ h.toFrame.one hn

theorem factor : Nonempty (Factor τ (C^9)) := by
  have hc := h.toFrame.pos
  exact ⟨{
    A := left τ
    B := fun w => radius w * core τ w 0
    U := fun w z => (core τ w 0)⁻¹ * core τ w z
    h := fun z => ratio τ z / ratio τ 0
    a_bound := fun hn hz => (h.left_bound hn (h.small hz)).mono
      (div_le_div_of_nonneg_right (h.pow9 3 (by decide)) (norm_nonneg _))
    b_bound := by
      intro w hw
      refine ((radius_bound hw).mul (h.core0 hw)).mono ?_
      change _ ≤ _ / D w
      rw [div_mul_eq_mul_div,←mul_div_assoc,one_mul]
      apply div_le_div_of_nonneg_right _ hw.le
      exact (mul_le_mul_of_nonneg_right h.two (by positivity : 0 ≤ C^4)).trans
        (by rw [←pow_succ']; exact h.pow9 _ (by decide))
    u_zero := fun hw => nonsing_inv_mul _ (h.unit hw)
    u_bound := by
      intro w z hw hz
      refine ((h.core0 hw).inv.mul (h.core_bound hw (h.small hz))).mono ?_
      rw [←pow_add,pow_succ' C 8]
      gcongr
      exact h.two
    u_det := fun hw _ => h.det_relative hw _
    analytic := by
      intro w z _ _
      refine analyticMat (fun i j => ?_)
      simp only [mul_apply,Fin.sum_univ_two]
      exact (analyticAt_const.mul (core_entry ..)).add (analyticAt_const.mul (core_entry ..))
    mul_eq := by
      intro w z hw _ _
      rw [J_eq,← core_return τ hw,left]
      simp only [smul_mul_assoc,mul_assoc]
      rw [←mul_assoc (core τ w 0),mul_nonsing_inv _ (h.unit hw),one_mul]
  }⟩

theorem control : Control τ (C^9) where
  n_bound hv := (h.toFrame.n_bound hv).trans
    (div_le_div_of_nonneg_right (by simpa using h.pow9 1 (by decide)) hv.le)
  n_inv_bound hv := (h.toFrame.n_inv hv).trans
    (div_le_div_of_nonneg_right (by simpa using h.pow9 1 (by decide)) hv.le)
  j_bound hv hw := (h.toFrame.j_bound hv hw).mono
    (div_le_div_of_nonneg_right (h.pow9 3 (by decide)) (by positivity))
  factor := h.factor

end Stock

theorem compact {S : Set ℍ} (hS : IsCompact S)
    (hi : ∀ τ ∈ S, 0.85 ≤ τ.im) (hr : ∀ τ ∈ S, |τ.re| ≤ 1) :
    ∃ C ≥ 1, ∀ τ ∈ S, Control τ C := by
  obtain ⟨_,hc,hs⟩ := stock hS hi hr
  exact ⟨_,one_le_pow₀ hc,fun τ ht => (hs τ ht).control⟩

theorem theta_ne {τ v} (h : 0 < dlat v) : theta τ v ≠ 0 :=
  theta_reduction theta_ne_large h

theorem laws_impl : Laws where
  addition := det_M
  theta_ne := theta_ne
  analytic := analyticM
  P_unitary := P_unitary
  P_twice := P_twice
  add_right := add_right
  add_left := add_left
  N_add := N_add
  modular := modular theta_ne
  cusp := cusp
  rate_bound := rates_bound
  rate_lip := rates_lip
  phase := fun h => phase (theta_ne h)
  J_continuous := fun _ w _ h => continuousJ (theta_ne h) w
  compact := compact

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta
