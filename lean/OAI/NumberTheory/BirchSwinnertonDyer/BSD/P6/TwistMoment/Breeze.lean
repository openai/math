module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Digamma
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Height on vertical lines and two-sided Stirling estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

open MeasureTheory

def wind (t : ℝ) := Real.log (1 + |t|)

lemma wind_nonneg (t : ℝ) : 0 ≤ wind t :=
  Real.log_nonneg (by simp)

lemma exp_wind (t : ℝ) : rexp (wind t) = 1 + |t| :=
  Real.exp_log (by positivity)

lemma wind_le (t : ℝ) : wind t ≤ |t| := by
  rw [← Real.exp_le_exp, exp_wind]
  linarith [Real.add_one_le_exp |t|]

@[simp] lemma wind_zero : wind 0 = 0 := by simp [wind]

@[simp] lemma wind_neg (t : ℝ) : wind (-t) = wind t := by simp [wind]

lemma wind_add (t u : ℝ) : wind (t+u) ≤ wind t + wind u := by
  rw [← Real.exp_le_exp, Real.exp_add, exp_wind, exp_wind, exp_wind]
  linarith [abs_add_le t u, mul_nonneg (abs_nonneg t) (abs_nonneg u)]

lemma wind_shift (t u : ℝ) : |wind (t+u) - wind t| ≤ wind u := by
  have h := wind_add (t+u) (-u)
  rw [add_neg_cancel_right, wind_neg] at h
  exact abs_le.mpr ⟨by linarith, by linarith [wind_add t u]⟩

lemma wind_loss (r : ℝ) (hr : 0 ≤ r) (t : ℝ) :
    r * wind t ≤ r^2 + 1 + |t| := by
  have h := lose_exp r hr (wind t)
  rw [exp_wind] at h
  linarith


lemma wind_integral (C : ℝ) :
    ∫ t, rexp (C - 2 * wind t) = rexp C * 2 := by
  have im : (fun x : ℝ => 1 + x) '' Set.Ioi 0 = Set.Ioi 1 := by
    rw [Set.image_add_left]; ext x
    simp
  have h := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := 0))
    (fun x _ => ((hasDerivAt_id' x).const_add 1).hasDerivWithinAt)
    (fun _ _ _ _ => add_left_cancel) (fun t => t ^ (-2 : ℝ))
  rw [im, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one] at h
  simp only [abs_one,one_smul,Real.one_rpow] at h
  have eq (t) : rexp (C - 2 * wind t) = rexp C * (1 + |t|) ^ (-2 : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, wind]; ring_nf
  simp_rw [eq]
  rw [integral_const_mul,
    integral_comp_abs (f := fun t => (1+t) ^ (-2 : ℝ)), ← h]
  ring

lemma wind_integrable (C : ℝ) :
    Integrable (fun t => rexp (C - 2 * wind t)) := by
  by_contra h
  have := integral_undef h
  rw [wind_integral] at this
  exact (show rexp C * 2 ≠ 0 by positivity) this

/-- Polynomial cost of powers of a point on a vertical line. -/
lemma tab_pylon (z : ℂ) :
    Tab z (wind z.re + wind z.im) := by
  rw [Tab, Real.exp_add, exp_wind, exp_wind]
  linarith [Complex.norm_le_abs_re_add_abs_im z,
    mul_nonneg (abs_nonneg z.re) (abs_nonneg z.im)]


/-! ## Stirling by starting at 1/2 and integrating digamma horizontally -/

lemma gamma_diff {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  rintro m rfl
  simp at hz
  exact not_lt_of_ge (Nat.cast_nonneg _) hz

private lemma gamma_deriv {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.log ‖Complex.Gamma (x + Complex.I*t)‖)
      (logDeriv Complex.Gamma (x + Complex.I*t)).re x := by
  let z : ℂ := x + Complex.I*t
  have hz : 0 < z.re := by simpa [z]
  have hn := Complex.Gamma_ne_zero_of_re_pos hz
  let f (y : ℂ) := Complex.Gamma (y + Complex.I*t) / Complex.Gamma z
  have fx : f x = 1 := div_self hn
  have hd : HasDerivAt f (logDeriv Complex.Gamma z) (x : ℂ) := by
    simpa only [mul_one,logDeriv_apply] using!
      ((gamma_diff hz).hasDerivAt.comp (h := fun y : ℂ => y + Complex.I*t) (x : ℂ)
        ((hasDerivAt_id' _).add_const (Complex.I*t))).div_const
        (Complex.Gamma z)
  have h : HasDerivAt (fun y => Complex.log (f y)) (logDeriv Complex.Gamma z) (x : ℂ) := by
    simpa only [fx,inv_one,one_mul] using!
      (Complex.hasDerivAt_log (z := f x) (by rw [fx]; simp)).comp _ hd
  apply (h.real_of_complex.add_const (Real.log ‖Complex.Gamma z‖)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  dsimp only [f]
  rw [Complex.log_re, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr _) (by simp [hn]), sub_add_cancel]
  exact Complex.Gamma_ne_zero_of_re_pos (by simpa)


private lemma cosh_log (x : ℝ) :
    |Real.log (Real.cosh x) - (|x|)| ≤ Real.log 2 := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · rw [← Real.exp_le_exp, Real.exp_sub, Real.exp_log (by positivity),
      Real.exp_log (by positivity), div_le_iff₀ (by positivity), ← Real.cosh_abs x, Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -|x| ≤ |x| by simp),Real.exp_pos |x|]
  · rw [← Real.exp_le_exp, Real.exp_sub, Real.exp_log (by positivity),
      Real.exp_log (by positivity), div_le_iff₀ (by positivity), ← Real.cosh_abs x, Real.cosh_eq]
    linarith [Real.exp_pos (-|x|)]

private lemma gamma_half (t : ℝ) :
    |Real.log ‖Complex.Gamma ((1/2 : ℝ) + Complex.I*t)‖ + π/2 * (|t|)| ≤
      |Real.log π| + Real.log 2 := by
  let z : ℂ := ((1/2 : ℝ) : ℂ) + Complex.I*t
  have conj : 1-z = (starRingEnd ℂ) z := by simp [z,map_ofNat]; ring
  have sin : Complex.sin (π * z) = Real.cosh (π*t) := by
    rw [show (π : ℂ)*z = π/2 + π*t*Complex.I by simp [z]; ring,
      Complex.sin_add, Complex.cos_mul_I]
    simp
  have h := congrArg (fun w => Real.log ‖w‖) (Complex.Gamma_mul_Gamma_one_sub z)
  rw [conj,sin,Complex.Gamma_conj,norm_mul,RCLike.norm_conj,← sq,Real.log_pow,norm_div] at h
  have q := abs_le.mp (cosh_log (π*t))
  rw [abs_mul,abs_of_pos Real.pi_pos] at q
  rw [Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_of_nonneg (Real.cosh_pos _).le,
    Real.log_div Real.pi_ne_zero (Real.cosh_pos _).ne'] at h
  dsimp only [z] at h
  norm_num only [Nat.cast_ofNat] at h
  apply abs_le.mpr

  constructor <;> linarith [abs_le.mp (le_refl |Real.log π|)]

private lemma psi (a b : ℝ) (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      |(logDeriv Complex.Gamma z).re - wind z.im| ≤ C := by
  obtain ⟨C, hC, h⟩ := P1.norm_logDeriv_Gammaℝ_sub_le (2*a) (2*b) (by positivity)
  refine ⟨C + |Real.log π + Real.log 2|, by positivity, fun z l r => ?_⟩
  have re : (2*z).re = 2*z.re := by simp
  have g := h (2*z) ⟨by rw [re]; linarith, by rw [re]; linarith⟩
  have im : 2 + |(2*z).im| = 2 * (1 + |z.im|) := by simp; ring
  rw [P1.logDeriv_Gammaℝ (by rw [re]; linarith),
    show 2*z/2 = z by ring, mul_div_cancel₀ _ (by norm_num),
    ← Complex.ofReal_log Real.pi_pos.le, im, Real.log_mul (by positivity) (by positivity)] at g
  have q := (Complex.abs_re_le_norm _).trans g
  rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, ← wind] at q
  rw [abs_le] at q ⊢
  constructor <;> linarith [abs_le.mp (le_refl |Real.log π + Real.log 2|)]


lemma gamma_est (a b : ℝ) (ha : 0 < a) :
    ∃ C, ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      Tab (Complex.Gamma z) (C + (z.re-1/2)*wind z.im - π/2 * |z.im|) ∧
      Tab (Complex.Gamma z)⁻¹ (C - (z.re-1/2)*wind z.im + π/2 * |z.im|) := by
  let l := min a (1/2)
  let r := max b (1/2)
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨C, hC, h⟩ := psi l r hl
  refine ⟨C*(r-l) + (|Real.log π| + Real.log 2), fun z u v => ?_⟩
  have x : 1/2 ∈ Set.Icc l r := ⟨min_le_right ..,le_max_right ..⟩
  have y : z.re ∈ Set.Icc l r := ⟨(min_le_left ..).trans u,v.trans (le_max_left ..)⟩
  have g := (convex_Icc l r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => ((gamma_deriv (hl.trans_le ht.1) z.im).sub
      ((hasDerivAt_id' t).mul_const (wind z.im))).hasDerivWithinAt)
    (C := C) (fun t ht => by
      simpa using h (t + Complex.I*z.im)
        (by simpa using ht.1) (by simpa using ht.2))
    x y
  rw [Real.norm_eq_abs,Pi.sub_apply,Pi.sub_apply,
    (show (z.re : ℂ) + Complex.I*z.im = z by rw [mul_comm,Complex.re_add_im]),
    Real.norm_eq_abs,abs_le] at g

  have cost := mul_le_mul_of_nonneg_left (show |z.re-1/2| ≤ r-l from
    abs_sub_le_iff.mpr ⟨sub_le_sub y.2 x.1,sub_le_sub x.2 y.1⟩) hC
  have start := abs_le.mp (gamma_half z.im)
  have pos : 0 < ‖Complex.Gamma z‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (ha.trans_le u))
  rw [Tab,Tab,norm_inv, ← Real.log_le_iff_le_exp pos,
    ← Real.log_le_iff_le_exp (inv_pos.mpr pos),Real.log_inv]
  constructor <;> linarith


lemma gamma_rapid (a b : ℝ) (ha : 0 < a) (r : ℝ) :
    ∃ C, ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      Tab (Complex.Gamma z) (C - r * wind z.im) := by
  obtain ⟨C,h⟩ := gamma_est a b ha
  refine ⟨C + |b+r|^2 + 1, fun z u v => (h z u v).1.mono ?_⟩
  have qr : z.re - 1/2 + r ≤ |b+r| := by linarith [le_abs_self (b+r)]
  linarith [mul_le_mul_of_nonneg_right qr (wind_nonneg z.im),
    wind_loss |b+r| (abs_nonneg _) z.im,
    mul_le_mul_of_nonneg_right Real.two_le_pi (abs_nonneg z.im)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
