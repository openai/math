module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta.Odd
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tropical column balance and cusp bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta

open Ell Matrix
open scoped Matrix.Norms.Elementwise MatrixGroups Real UpperHalfPlane

private def offset (v w : V) (j : Fin 2) :=
  min (dz (v 1/2 + w 1 + j.val/2)) (dz (v 1/2 - w 1 + j.val/2))

private theorem rate (v w j) : rates v w j = 2*π * offset v w j ^ 2 := rfl

private theorem os0 (v w j) : 0 ≤ offset v w j := le_min (dz_nonneg _) (dz_nonneg _)

private theorem osh (v w j) : offset v w j ≤ 1/2 := (min_le_left ..).trans (dz_le_half _)

theorem rates_nonneg (v w j) : 0 ≤ rates v w j := by rw [rate]; positivity

theorem rates_bound (v w j) : |rates v w j| ≤ 8 := by
  rw [abs_of_nonneg (rates_nonneg ..),rate]
  have h : offset v w j ^ 2 ≤ 1 :=
    pow_le_one₀ (os0 ..) ((osh ..).trans (by norm_num))
  apply (mul_le_of_le_one_right (by positivity) h).trans
  linarith [Real.pi_lt_four]

private theorem off_lip (v v' w j) : |offset v w j - offset v' w j| ≤ dist v v' := by
  have hh : |v 1 - v' 1| ≤ dist v v' := by
    rw [dist_eq_norm]
    exact norm_le_pi_norm (v-v') 1
  have H (x y : ℝ) (h : x-y = (v 1 - v' 1)/2) :
      |dz x - dz y| ≤ dist v v' := by
    have q := dz_lip.dist_le_mul x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,h,abs_div] at q
    norm_num at q
    linarith [dist_nonneg (x:=v) (y:=v')]
  exact (abs_min_sub_min_le_max ..).trans (max_le (H _ _ (by ring)) (H _ _ (by ring)))

theorem rates_lip (v v' w j) : |rates v w j - rates v' w j| ≤ 8 * dist v v' := by
  rw [rate,rate,←mul_sub,sq_sub_sq,abs_mul,abs_of_pos (show 0 < 2*π by positivity),
    abs_mul,abs_of_nonneg (add_nonneg (os0 ..) (os0 ..))]
  gcongr
  · exact mul_nonneg (add_nonneg (os0 ..) (os0 ..)) (abs_nonneg _)
  · linarith [Real.pi_lt_four]
  · apply le_trans _ (off_lip v v' w j)
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [osh v w j,osh v' w j])

/-- Tropical parallelogram bound. -/
theorem tax (x y) :
    dz (x+y)^2 + dz (x-y)^2 ≤ 2 * (dz x ^ 2 + dz y ^ 2) := by
  have key z n : dz z ^ 2 ≤ (z - (n:ℤ))^2 :=
    (pow_le_pow_left₀ (dz_nonneg z) (dz_le z n) _).trans_eq (sq_abs _)
  apply (add_le_add (key _ (round x + round y)) (key _ (round x - round y))).trans_eq
  rw [dz_eq,dz_eq,sq_abs,sq_abs]
  push_cast
  ring

private theorem balance (x y) :
    dz (x+y+1/2)^2 + dz (x-y+1/2)^2 ≤
      2 * (min (dz x) (dz y)^2 + min (dz (x+1/2)) (dz (y+1/2))^2) := by
  rcases le_total (dz x) (dz y) with h|h
  · rw [min_eq_left h,min_eq_right (by rw [dz_half,dz_half]; linarith),
      add_assoc,show dz (x-y+1/2) = dz (x-(y+1/2)) by
        rw [← dz_add_intCast (x-(y+1/2)) 1]; push_cast; ring_nf]
    exact tax ..
  · rw [min_eq_right h,min_eq_left (by rw [dz_half,dz_half]; linarith),
      add_right_comm x y, sub_add_eq_add_sub, add_comm (dz y ^ 2)]
    exact tax ..

theorem rates_ge (v w) :
    energy v + energy ((2:ℝ) • w) ≤ rates v w 0 + rates v w 1 := by
  have h := balance (v 1/2 + w 1) (v 1/2 - w 1)
  rw [show v 1/2 + w 1 + (v 1/2 - w 1) = v 1 by ring,
      show v 1/2 + w 1 - (v 1/2 - w 1) = 2*w 1 by ring] at h
  simp only [energy,rates,Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,
    zero_div,add_zero,Pi.smul_apply,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

/-- Gaussian majorant after scaling out the nearest integer term. -/
def major (n : ℤ) := Real.exp (-π * ((n:ℝ)^2 - |(n:ℝ)|))

theorem summable_major : Summable major := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound (1/2) (show 0 < (1:ℝ) by norm_num) 0
  norm_num at h
  unfold major
  simpa [neg_mul]

def mass := ∑' n : ℤ, major n

theorem mass_nonneg : 0 ≤ mass := tsum_nonneg (fun _ => (Real.exp_pos _).le)

theorem major_bound {y : ℝ} (hy : 0.85 ≤ y) (x : ℝ) (n : ℤ) :
    Real.exp (-2*π*y*(x + (n-(round x : ℝ)))^2) *
    Real.exp (y * (2*π*dz x^2)) ≤ major n := by
  let r := x - (round x : ℝ)
  rw [major,← Real.exp_add,Real.exp_le_exp,dz_eq,sq_abs,
    show x + (n - (round x : ℝ)) = n + r by dsimp [r]; ring]
  have hN : |(n:ℝ)| ≤ (n:ℝ)^2 := by
    exact_mod_cast ((Int.le_self_sq |n|).trans_eq (sq_abs _))
  have hb : -(2 * (n:ℝ) * r) ≤ |(n:ℝ)| := by
    have h : |r| ≤ 1/2 := abs_sub_round _
    calc
      _ ≤ |2 * (n:ℝ) * r| := neg_le_abs _
      _ ≤ _ := by rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]; nlinarith [abs_nonneg (n:ℝ)]
  have he : (n:ℝ)^2 - |(n:ℝ)| ≤ ((n:ℝ)+r)^2 - r^2 := by linarith
  have hg := mul_le_mul (show π ≤ 2*π*y by nlinarith [Real.pi_pos]) he (by linarith) (by
    have : 0 ≤ y := by linarith
    positivity)
  linarith

theorem R_bound {τ : ℍ} (hy : 0.85 ≤ τ.im) (v : V) (j : Fin 2) :
    ‖R τ v j‖ * Real.exp (τ.im * (2*π*dz (v 1 + j.val/2)^2)) ≤ mass := by
  let x : ℝ := v 1 + j.val/2
  let C := Real.exp (τ.im * (2*π*dz x^2))
  have h := (hasSumT τ (ell τ v) j).mul_left (e (v 1 * ell τ v))
  replace h := ((Equiv.subRight (round x)).hasSum_iff.mpr (h.mul_right (C:ℂ)))
  suffices ht : ‖R τ v j * C‖ ≤ mass by
    simpa only [norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ C from (Real.exp_pos _).le)] using ht
  refine h.norm_le_of_bounded summable_major.hasSum (fun n => ?_)
  simp only [Function.comp_apply,Equiv.subRight_apply,TT,←e_add,norm_mul,norm_e,
    Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ C from (Real.exp_pos _).le)]
  refine le_trans (le_of_eq ?_) (major_bound hy x n)
  congr 2
  push_cast
  simp [x,ell_im,pow_two]
  ring

theorem M_scaled_entry {τ : ℍ} (hy : 0.85 ≤ τ.im) (v w σ j) :
    ‖M τ v w σ j‖ * Real.exp (τ.im * rates v w j) ≤ mass := by
  rw [M,of_apply,norm_mul]
  have hn : ‖e (sgn σ * br v w / 2)‖ = 1 := by simp [norm_e]
  rw [hn,one_mul,rate]
  have hh : offset v w j ≤ dz (((2:ℝ)⁻¹ • v + sgn σ • w) 1 + j.val/2) := by
    fin_cases σ <;>
      simp [offset,sub_eq_add_neg,div_eq_inv_mul]
  apply le_trans _ (R_bound hy ((2:ℝ)⁻¹ • v + sgn σ • w) j)
  have hz := os0 v w j
  gcongr

theorem M_bound {τ : ℍ} (hy : 0.85 ≤ τ.im) (v w) : ‖M τ v w‖ ≤ mass := by
  refine (norm_le_iff mass_nonneg).mpr (fun σ j => le_trans ?_ (M_scaled_entry hy v w σ j))
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr
    (mul_nonneg τ.im_pos.le (rates_nonneg ..)))

def scaled (τ : ℍ) (v w) :=
  M τ v w * diagonal (fun j => (Real.exp (τ.im * rates v w j) : ℂ))

theorem scaled_norm {τ : ℍ} (hy : 0.85 ≤ τ.im) (v w) : ‖scaled τ v w‖ ≤ mass := by
  apply (norm_le_iff mass_nonneg).mpr
  intro σ j
  rw [scaled,mul_diagonal,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact M_scaled_entry hy v w σ j

theorem scaled_det {τ : ℍ} (hy : 0.85 ≤ τ.im) (v w) :
    dstar v * dstar ((2:ℝ) • w) ≤ 16 * ‖(scaled τ v w).det‖ := by
  refine le_trans (mul_le_mul (dstar_le_theta hy v) (dstar_le_theta hy _)
    (dstar_nonneg _) (by positivity)) ?_
  rw [scaled,det_mul,det_M,det_diagonal,Fin.prod_univ_two,←Complex.ofReal_mul,← Real.exp_add,
    ←mul_add,norm_mul,norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ = 16 * (‖theta τ v‖ * ‖theta τ ((2:ℝ) • w)‖ *
        Real.exp (τ.im * (energy v + energy ((2:ℝ) • w)))) := by
          rw [mul_add,Real.exp_add]
          ring
    _ ≤ _ := by gcongr 4; exact rates_ge v w

theorem mat_inv (A : Mat2) : ‖A⁻¹‖ ≤ ‖A.det‖⁻¹ * ‖A‖ := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv,norm_smul,norm_inv]
  gcongr
  rw [adjugate_fin_two]
  apply (norm_le_iff (norm_nonneg A)).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> exact norm_entry_le_entrywise_sup_norm A

theorem Both.mono {A C C'} (h : Both A C) (le : C ≤ C') : Both A C' :=
  ⟨h.isUnit,h.norm_le.trans le,h.inv_le.trans le⟩

theorem both {A : Mat2} {a b : ℝ} (hb : 1 ≤ b) (ha : ‖A‖ ≤ a)
    (hd : 1 ≤ b * ‖A.det‖) : Both A (a*b) := by
  have h0 : 0 < ‖A.det‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hd) (by linarith)
  refine ⟨?_, ha.trans (le_mul_of_one_le_right ((norm_nonneg A).trans ha) hb), ?_⟩
  · rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]; exact norm_pos_iff.mp h0
  rw [mul_comm]
  exact (mat_inv A).trans (mul_le_mul ((inv_le_iff_one_le_mul₀ h0).mpr hd)
    ha (norm_nonneg _) (by linarith))

theorem both_div {A : Mat2} {a b d : ℝ} (hd : 0 < d) (hb : d ≤ b) (ha : ‖A‖ ≤ a)
    (hl : d ≤ b * ‖A.det‖) : Both A (a*b/d) := by
  rw [mul_div_assoc]
  exact both ((one_le_div hd).mpr hb) ha (by rwa [div_mul_eq_mul_div,one_le_div hd])


theorem dlat_product (v w) : dlat v * dlat w ≤ 1 := by
  nlinarith [dlat_le_half v,dlat_le_half w,dlat_nonneg v,dlat_nonneg w]

theorem cusp :
    ∃ C ≥ (1 : ℝ), ∀ {τ : ℍ}, 1 ≤ τ.im → ∀ {v w}, 0 < dlat v → 0 < dlat ((2:ℝ) • w) →
      Both (scaled τ v w) (C / (dstar v * dstar ((2:ℝ) • w))) := by
  refine ⟨max 1 (mass * 16), le_max_left .., ?_⟩
  intro τ ht v w hv hw
  have hy : 0.85 ≤ τ.im := by linarith
  have hd := mul_pos ((dstar_pos _).mpr hv) ((dstar_pos _).mpr hw)
  refine (both_div hd ?_ (scaled_norm hy v w) (scaled_det hy v w)).mono
    (div_le_div_of_nonneg_right (le_max_right ..) hd.le)
  exact (mul_le_mul (dstar_le _) (dstar_le _) (dstar_nonneg _) (dlat_nonneg _)).trans
    ((dlat_product ..).trans (by norm_num))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta
