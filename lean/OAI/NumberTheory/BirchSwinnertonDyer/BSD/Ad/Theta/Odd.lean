module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Odd theta lower bound in the cusp
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta

open Ell Matrix
open scoped Matrix.Norms.Elementwise MatrixGroups Real UpperHalfPlane

theorem dz_small {x} (hx : |x| ≤ 1/2) : dz x = |x| := by
  obtain h|h := lt_or_eq_of_le ((le_abs_self x).trans hx)
  · rw [dz_eq,round_eq_zero_iff.mpr ⟨(abs_le.mp hx).1,h⟩]
    simp
  · subst x
    have hr : round ((1:ℝ)/2) = 1 := round_eq_iff.mpr (by constructor <;> norm_num)
    rw [dz_eq,hr]
    norm_num

theorem dz_half_small {x} (hx : |x| ≤ 1/2) : dz (x+1/2) = 1/2 - |x| := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  rcases le_total x 0 with h|h
  · rw [dz_small (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonneg (by linarith),abs_of_nonpos h]
    ring
  · rw [show x+1/2 = x-1/2 + (1:ℤ) by push_cast; ring,dz_add_intCast,
      dz_small (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonpos (by linarith),abs_of_nonneg h]
    ring

theorem dz_half (x) : dz (x+1/2) = 1/2 - dz x := by
  rw [← dz_sub_intCast (x+1/2) (round x),add_sub_right_comm,dz_half_small (abs_sub_round x),
    dz_eq]

theorem dz_chord (x : ℝ) : 4 * dz x ≤ ‖e (x : ℂ) - 1‖ := by
  let u := x - (round x : ℝ)
  have hu : |u| ≤ 1/2 := abs_sub_round x
  have he : e x = Complex.exp (Complex.I * (↑(2*(π*u)) : ℂ)) := by
    rw [e_eq _ (u : ℂ) (round x) (by simp [u]),e]
    congr 1
    push_cast
    ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hx : |π*u| ≤ π/2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  have h := Real.mul_abs_le_abs_sin hx
  rw [abs_mul,abs_of_pos Real.pi_pos,← mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at h
  rw [dz_eq]; change 4 * |u| ≤ _
  linarith

theorem chord_complex (z : ℂ) (h : ‖e z‖ ≤ 1) :
    2 * dz z.re ≤ ‖1 - e z‖ := by
  have he : e z.re - e z = ((1 - ‖e z‖ : ℝ) : ℂ) * e z.re := by
    rw [norm_e,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
    congr 1
    rw [Complex.ofReal_exp,e,e,←Complex.exp_add]
    congr 1
    push_cast
    conv_lhs => rw [← Complex.re_add_im z]
    linear_combination (2 * π * z.im) * Complex.I_sq
  have h1 := norm_sub_le_norm_sub_add_norm_sub (e z.re) (e z) 1
  rw [he,norm_mul,norm_e_real,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr h),norm_sub_rev (e z)] at h1
  have h2 := norm_sub_norm_le 1 (e z)
  rw [norm_one] at h2
  linarith [dz_chord z.re]

theorem ell_im (τ : ℍ) (v) : (ell τ v).im = τ.im * v 1 := by simp [ell_apply]

theorem radius_le (τ : ℍ) (v) (hv : 0 ≤ v 1) : ‖e (ell τ v)‖ ≤ 1 := by
  rw [norm_e,ell_im,Real.exp_le_one_iff,neg_mul,neg_mul,neg_nonpos]
  positivity

theorem d_le_chord {τ : ℍ} (ht : 0.85 ≤ τ.im) (v : V)
    (hv : 0 ≤ v 1) (hv' : v 1 ≤ 1/2) :
    dstar v ≤ ‖1 - e (ell τ v)‖ ∧
      (|τ.re| ≤ 1 → dlat v ≤ 2 * ‖1 - e (ell τ v)‖) := by
  have hr : ‖e (ell τ v)‖ ≤ 1 - v 1 := by
    rw [norm_e,ell_im,neg_mul,neg_mul,Real.exp_neg,
      inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h : 1 + 2 * v 1 ≤ Real.exp (2 * π * (τ.im * v 1)) := by
      apply le_trans _ (Real.add_one_le_exp _)
      rw [← mul_assoc]
      nlinarith [show 2 ≤ 2 * π * τ.im by nlinarith [Real.pi_gt_three]]
    nlinarith
  have hc := chord_complex _ (radius_le τ v hv)
  have hd : dz (v 1) = v 1 := by
    rw [dz_small (by rwa [abs_of_nonneg hv]), abs_of_nonneg hv]
  have hb : v 1 ≤ ‖1 - e (ell τ v)‖ := by
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [norm_one]; linarith
  have hx : (ell τ v).re = v 0 + τ.re * v 1 := by simp [ell_apply]
  rw [hx] at hc
  rw [dstar_eq,dlat_eq,hd]
  constructor
  · split
    · rename_i h
      rw [h,mul_zero,add_zero] at hc
      linarith [dz_nonneg (v 0)]
    · exact hb
  · intro h
    have h' := dz_lip.dist_le_mul (v 0) (v 0 + τ.re * v 1)
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,← sub_sub,sub_self,
      zero_sub,abs_neg,abs_mul,abs_of_nonneg hv,abs_le] at h'
    exact max_le (by nlinarith) (by linarith)

/-- Power of the odd theta cusp exponential. -/
def energy (v : V) : ℝ := π * dz (v 1 + 1/2)^2

theorem energy_neg (v) : energy (-v) = energy v := by simp [energy,dz_half,-one_div]

theorem energy_add (v n) : energy (v + zcast n) = energy v := by simp [energy,dz_half,-one_div]

namespace PairEstimate

/-- Negative half term. -/
def q (τ : ℍ) (v : V) (n : ℕ) : ℂ :=
  e (v 1 * ell τ v / 2) * OT τ (ell τ v) (-(n+1))

def pair (τ : ℍ) (v : V) (n : ℕ) : ℂ :=
  q τ v n * (1 - e (ell τ v) ^ (2*n+1))

theorem sum (τ v) : HasSum (pair τ v) (theta τ v) := by
  refine ((hasSumO ..).nat_add_neg_add_one.mul_left _).congr_fun (fun n => ?_)
  rw [pair,q,mul_assoc]
  congr 1
  rw [mul_sub,mul_one,sub_eq_add_neg,add_comm]
  congr 1
  rw [OT,OT]
  have h : ∀ z (k : ℕ), e z ^ k = e (k*z) := by
    intros; rw [e,e,mul_left_comm,Complex.exp_nat_mul]
  rw [h,←e_add,neg_e]
  apply e_eq _ _ (-(n:ℤ))
  push_cast
  ring

theorem norm_q (τ : ℍ) (v : V) (n) :
    ‖q τ v n‖ = Real.exp (-π * τ.im * (n + (1/2 - v 1))^2) := by
  rw [q, OT, ←e_add, norm_e]
  simp [ell_im,pow_two]
  ring

private theorem ratio : Real.exp (-(5/2)) ≤ 1/9 := by
  rw [Real.exp_neg,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  rw [show (5/2 : ℝ) = 1+1+1/2 by norm_num, Real.exp_add, Real.exp_add]
  calc
    (9:ℝ) ≤ (5/2)*(5/2)*(1/2+1) := by norm_num
    _ ≤ _ := by
      have h : 5/2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact mul_le_mul (by gcongr) (Real.add_one_le_exp _) (by norm_num) (by positivity)

theorem q_le {τ : ℍ} (ht : 0.85 ≤ τ.im) {v : V} (hv' : v 1 ≤ 1/2) (n : ℕ) :
    ‖q τ v n‖ ≤ ‖q τ v 0‖ * (1/9)^n := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le ratio n) (norm_nonneg _))
  rw [norm_q,norm_q,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp,Nat.cast_zero,zero_add]
  have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  have h1 : 5/2 ≤ π * τ.im := by nlinarith [Real.pi_gt_three]
  have h2 : (1/2 - v 1)^2 + n ≤ (n + (1/2 - v 1))^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ π * τ.im by positivity)]

private theorem poly {t : ℂ} (ht : ‖t‖ ≤ 1) (k : ℕ) :
    ‖1 - t^k‖ ≤ k * ‖1 - t‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,show 1 - t^k*t = 1 - t^k + t^k*(1-t) by ring,
      Nat.cast_succ,add_mul,one_mul]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_pow]
    exact add_le_add ih (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht))

theorem pair_le {τ : ℍ} (ht : 0.85 ≤ τ.im) {v : V} (hv : 0 ≤ v 1) (hv' : v 1 ≤ 1/2)
    (n : ℕ) :
    ‖pair τ v n‖ ≤ ‖pair τ v 0‖ * (1/3)^n := by
  have hn : ((2*n+1:ℕ) : ℝ) ≤ 3^n := by
    push_cast
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Nat.cast_succ]; linarith
  rw [pair,pair,norm_mul,norm_mul,mul_zero,zero_add,pow_one]
  calc
    _ ≤ (‖q τ v 0‖ * (1/9)^n) * (3^n * ‖1 - e (ell τ v)‖) :=
      mul_le_mul (q_le ht hv' n)
        ((poly (radius_le τ v hv) _).trans (by gcongr)) (norm_nonneg _) (by positivity)
    _ = _ := by rw [show (1/3:ℝ) = 1/9*3 by norm_num,mul_pow]; ring

theorem lead {τ : ℍ} (ht : 0.85 ≤ τ.im) {v : V} (hv : 0 ≤ v 1) (hv' : v 1 ≤ 1/2) :
    ‖pair τ v 0‖ ≤ 2 * ‖theta τ v‖ := by
  have hr := (hasSum_nat_add_iff' 1).mpr
    ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)).mul_left
      ‖pair τ v 0‖)
  have h := ((hasSum_nat_add_iff' 1).mpr (sum τ v)).norm_le_of_bounded hr
    (fun _ => pair_le ht hv hv' _)
  simp only [Finset.sum_range_one,pow_zero,mul_one] at h
  rw [norm_sub_rev] at h
  linarith [norm_sub_norm_le (pair τ v 0) (theta τ v)]

end PairEstimate

theorem estimate {τ : ℍ} (ht : 0.85 ≤ τ.im) (v : V) :
    Real.exp (-(τ.im * energy v)) * dstar v ≤ 4 * ‖theta τ v‖ ∧
    (|τ.re| ≤ 1 → Real.exp (-(τ.im * energy v)) * dlat v ≤ 4 * ‖theta τ v‖) := by
  wlog hv : |v 1| ≤ 1/2 generalizing v
  · let n : Z := ![0,round (v 1)]
    have h : |(v + zcast (-n)) 1| ≤ 1/2 := by
      simpa [n,sub_eq_add_neg] using abs_sub_round (v 1)
    simpa only [energy_add,dstar_add_zcast,dlat_add_zcast,norm_theta_add] using this _ h
  wlog hv' : 0 ≤ v 1 generalizing v
  · simpa [energy_neg,dstar_eq,dlat_eq,theta_neg] using
      this (-v) (by simpa using hv) (by simp; linarith)
  have hx := (abs_le.mp hv).2
  have h := PairEstimate.lead ht hv' hx
  have hq : ‖PairEstimate.q τ v 0‖ = Real.exp (-(τ.im * energy v)) := by
    rw [PairEstimate.norm_q,energy,dz_half,dz_small hv,abs_of_nonneg hv']
    push_cast
    ring_nf
  rw [PairEstimate.pair,norm_mul,hq,mul_zero,zero_add,pow_one] at h
  obtain ⟨h1,h2⟩ := d_le_chord ht v hv' hx
  have hpos := (Real.exp_pos (-(τ.im * energy v))).le
  constructor
  · linarith [mul_le_mul_of_nonneg_left h1 hpos, norm_nonneg (theta τ v)]
  · intro hr
    linarith [mul_le_mul_of_nonneg_left (h2 hr) hpos]

theorem theta_ne_large {τ : ℍ} {v} (ht : 0.85 ≤ τ.im) (hv : 0 < dlat v) :
    theta τ v ≠ 0 := by
  intro h
  have q := (estimate ht v).1
  rw [h,norm_zero,mul_zero] at q
  exact (mul_pos (Real.exp_pos _) ((dstar_pos v).mpr hv)).not_ge q

theorem dstar_le_theta {τ : ℍ} (ht : 0.85 ≤ τ.im) (v : V) :
    dstar v ≤ Real.exp (τ.im * energy v) * (4 * ‖theta τ v‖) := by
  rw [←inv_mul_le_iff₀ (Real.exp_pos _), ←Real.exp_neg]
  exact (estimate ht v).1

theorem compact_odd {K : Set ℍ} (hK : IsCompact K)
    (hi : ∀ τ ∈ K, 0.85 ≤ τ.im) (hr : ∀ τ ∈ K, |τ.re| ≤ 1) :
    ∃ C ≥ 1, ∀ τ ∈ K, ∀ v, ‖theta τ v‖ ≤ C ∧ dlat v ≤ C * ‖theta τ v‖ := by
  have h := hK.prod (isCompact_closedBall (0:V) 1)
  obtain ⟨C₁,h₁⟩ := h.exists_bound_of_continuousOn (f := fun p => theta p.1 p.2) (by fun_prop)
  obtain ⟨C₂,h₂⟩ := h.exists_bound_of_continuousOn
    (f := fun p => Real.exp (p.1.im * energy p.2) * 4) (by unfold energy; fun_prop)
  refine ⟨max 1 (max C₁ C₂),le_max_left ..,fun τ ht v => ?_⟩
  wlog hv : v ∈ Metric.closedBall (0:V) 1 generalizing v
  · rw [← frac_add_cast v,norm_theta_add,dlat_add_zcast]
    exact this _ (by simpa using norm_frac_le v)
  constructor
  · exact (h₁ (τ,v) ⟨ht,hv⟩).trans (by simp)
  · have : Real.exp (τ.im * energy v) * 4 ≤ C₂ :=
      (le_abs_self _).trans (h₂ (τ,v) ⟨ht,hv⟩)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (this.trans (by simp)) (norm_nonneg _))
    rw [mul_assoc,←inv_mul_le_iff₀ (Real.exp_pos _), ←Real.exp_neg]
    exact (estimate (hi τ ht) v).2 (hr τ ht)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta
