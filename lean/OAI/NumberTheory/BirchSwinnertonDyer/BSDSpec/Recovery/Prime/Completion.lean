module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Weil
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Corr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Centralize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Fourier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Digamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Y estimate

Quantitative cost of the completion term for the opposed boxes.
Conductor exactly; gamma via the cosine kernel.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime

open BSD P1 Common MeasureTheory Set Real

/-!
## Box frequency density

The Y (completion) term in the Weil formula uses this
frequency density for each irreducible. We compute
its integral, proportional to the degree (by Fourier inversion
for all central correlations). We also prepare an estimate for
its modulation by one minus a cosine.
-/

open scoped Matrix.Norms.Frobenius

namespace Pair

variable {G : Type} [Group G] [Finite G]
  (b : Pair) (g : G)

def rho (r : Irr G) (y : ℝ) := ‖fourier r (b.test g) (center y)‖^2 / (2*π)

lemma rho_nonneg (r : Irr G) (y : ℝ) : 0 ≤ b.rho g r y := by
  unfold rho
  positivity

lemma rho_integrable (r : Irr G) : Integrable (b.rho g r) :=
  ((b.bv g).integrable_fourier_norm_sq r).div_const _

def bulk (y : ℝ) := ∑ r : Irr G, r.d * b.rho g r y

lemma bulk_nonneg (y : ℝ) : 0 ≤ b.bulk g y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (b.rho_nonneg ..)

lemma bulk_integrable : Integrable (b.bulk g) :=
  integrable_finsetSum _ fun _ _ => (b.rho_integrable ..).const_mul _

private lemma frequencies {L : Law G} (hL : L.IsCentral) (t : ℝ) :
    ∑ r : Irr G, (∫ y : ℝ, (b.rho g r y : ℂ) * Complex.exp (-Complex.I*y*t)) *
      L.expect r.char = (corr L (b.test g) (b.test g) t : ℂ) := by
  rw [(b.bv g).corr_formula_diag hL]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_div_assoc, ← integral_div, mul_comm]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [rho]
  push_cast
  ring

open Classical in
private lemma colors :
    ∑ r : Irr G, ((∫ y, b.rho g r y : ℝ) : ℂ) • r.char =
      fun h => if h = 1 then 2*(b.a:ℂ)/Nat.card G else (0 : ℂ) := by
  ext1 h
  let L := (Law.point h).centralize
  have hc (r : Irr G) : L.expect r.char = r.char h := by
    simp [L, Law.centralize, Irr.char_conj]
  have hi : L 1 = if h = 1 then 1 else 0 := by
    have he (x : G) : 1 = x*h*x⁻¹ ↔ h = 1 := by rw [eq_comm,mul_inv_eq_one]; simp
    simp [L, Law.centralize, Law.bind_apply, Law.point_map, Law.point_apply, he]
  have hf := b.frequencies g (L := L) ((Law.point h).isCentral_centralize) 0
  simpa [Finset.sum_apply,hc,b.gauge_zero,hi,integral_complex_ofReal,apply_ite Complex.ofReal] using hf

lemma integral_rho (r : Irr G) :
    ∫ y, b.rho g r y = 2*b.a*r.d / (Nat.card G : ℝ)^2 := by
  classical
  let := Fintype.ofFinite G
  apply Complex.ofReal_injective
  have h := congrArg r.coeff (b.colors g)
  simp [Irr.coeff_char] at h
  rw [h, Irr.coeff_apply]
  simp
  ring

private def wave (t y : ℝ) := Complex.exp (-Complex.I*y*t)

private lemma twirl {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    Integrable (fun y => f y * wave t y) := by
  unfold wave
  exact hf.ofReal.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun y => by simp [Complex.norm_exp])

private lemma wave_re (t x y : ℝ) :
    RCLike.re ((x:ℂ)*wave t y) = x*cos (y*t) := by
  simp [wave, Complex.exp_re]

private lemma bulk_spin (t : ℝ) :
    (∫ y, b.bulk g y * wave t y) = (corr (Law.point 1) (b.test g) (b.test g) t : ℂ) := by
  classical
  have hL : (Law.point (1:G)).IsCentral := fun _ _ => by simp [Law.point_apply, mul_inv_eq_one]
  rw [← b.frequencies _ hL]
  simp only [bulk, Complex.ofReal_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun _ _ => twirl ((b.rho_integrable ..).const_mul _) _)]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [wave,mul_assoc, integral_const_mul]
  rw [mul_comm]

lemma integral_twist (t : ℝ) :
    ∫ y, b.bulk g y * cos (y*t) = corr (Law.point 1) (b.test g) (b.test g) t := by
  simp only [← wave_re]
  rw [integral_re (twirl (b.bulk_integrable g) t), bulk_spin]
  rfl

lemma integral_bulk : ∫ y, b.bulk g y = 2*b.a/Nat.card G := by
  classical
  simpa [b.gauge_zero, Law.point_apply] using b.integral_twist g 0

lemma integral_drop {t : ℝ} (ht : 0 ≤ t) :
    ∫ y, b.bulk g y * (1-cos (y*t)) ≤ 2*t/Nat.card G := by
  simp_rw [mul_sub,mul_one]
  have hi := (twirl (b.bulk_integrable g) t).re
  simp only [wave_re] at hi
  rw [integral_sub (b.bulk_integrable g) hi, integral_bulk, integral_twist]
  exact b.drop g ht

end Pair

/-- Nonnegative cosine kernel for the Gamma upper bound. -/
def sting (y t : ℝ) := exp (-t) / (2*t) * (1-cos (y*t))

lemma sting_nonneg (y : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ sting y t :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _))

def fee (y : ℝ) := ∫ t in Ioi 0, sting y t

namespace Pair

variable {G : Type} [Group G] [Finite G]
  (b : Pair) (g : G)

private lemma fee_at {t : ℝ} (ht : 0 < t) :
    (∫ y, b.bulk g y * sting y t) ≤ exp (-t) / Nat.card G := by
  simp only [sting, mul_left_comm (b.bulk g _), integral_const_mul]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (b.integral_drop g ht.le) (by positivity)
    _ = _ := by field_simp

private lemma fee_prod :
    Integrable (fun z : ℝ × ℝ => b.bulk g z.2 * sting z.2 z.1)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => b.bulk g z.2 * sting z.2 z.1)
      ((volume.restrict (Ioi 0)).prod volume) :=
    (b.bulk_integrable g).aestronglyMeasurable.comp_snd.mul (by unfold sting; fun_prop)
  rw [integrable_prod_iff hm]
  constructor
  · refine ae_of_all _ fun t => ?_
    have hi := (twirl (b.bulk_integrable g) t).re
    simp only [wave_re] at hi
    dsimp only
    simp only [sting, mul_left_comm (b.bulk g _), mul_sub (b.bulk g _), mul_one]
    exact ((b.bulk_integrable g).sub hi).const_mul _
  · apply ((integrableOn_exp_neg_Ioi (0:ℝ)).div_const (Nat.card G : ℝ)).mono'
      hm.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : 0 < t := ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp_rw [Real.norm_of_nonneg (mul_nonneg (b.bulk_nonneg ..) (sting_nonneg _ ht.le))]
    exact b.fee_at g ht

lemma fee_integrable :
    Integrable (fun y => b.bulk g y * fee y) := by
  simp only [fee, ← integral_const_mul]
  exact (b.fee_prod g).integral_prod_right

lemma fee_budget :
    (∫ y, b.bulk g y * fee y) ≤ 1 / Nat.card G := by
  simp only [fee, ← integral_const_mul]
  rw [integral_integral_swap (f := fun y t => b.bulk g y * sting y t) (b.fee_prod g).swap]
  calc
    _ ≤ ∫ t in Ioi 0, exp (-t) / Nat.card G := by
      refine integral_mono_ae (b.fee_prod g).integral_prod_left
        ((integrableOn_exp_neg_Ioi _).div_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact b.fee_at g ht
    _ = _ := by rw [integral_div, integral_exp_neg_Ioi_zero]

end Pair
/-! ## Gamma upper bound -/

private lemma anchor : (logDeriv Complex.Gammaℝ 2).re ≤ -3/4 := by
  have : 1 ≤ log π := (le_log_iff_exp_le pi_pos).mpr (exp_one_lt_three.trans pi_gt_three).le
  rw [logDeriv_Gammaℝ (by norm_num), div_self (by norm_num : (2:ℂ) ≠ 0)]
  rw [show logDeriv Complex.Gamma 1 = _ from Complex.digamma_one,
    ← Complex.ofReal_log pi_pos.le]
  norm_num
  linarith [one_half_lt_eulerMascheroniConstant]

private lemma rate {t : ℝ} (ht : 0 < t) :
    1 / (exp (2*t)-1) ≤ exp (-t) / (2*t) := by
  rw [div_le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))) (by positivity),
    mul_sub, ← exp_add]
  have h := self_le_sinh_iff.mpr ht.le
  rw [sinh_eq] at h
  rw [show -t+2*t=t by ring]
  linarith

private lemma shake (z : ℂ) {t : ℝ} (ht : 0 < t) :
    gammaNoise z t + Complex.exp (-z*t) =
      (1-Complex.exp (-z*t)) / ((exp (2*t)-1 : ℝ) : ℂ) := by
  let u : ℂ := exp (2*t)
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  have hv : u ≠ 1 := by
    unfold u
    exact_mod_cast (one_lt_exp_iff.mpr (by positivity : 0 < 2*t)).ne'
  have m : Complex.exp (-2*t) = u⁻¹ := by simp [u,Complex.ofReal_exp,Complex.exp_neg]
  rw [gammaNoise,m,Complex.ofReal_sub,Complex.ofReal_one]
  change _ = _ / (u - 1)
  field_simp
  ring

private lemma oscill (z : ℂ) (hz : 0 < z.re) {t : ℝ} (ht : 0 < t) :
    1 - (Complex.exp (-z*t)).re ≤ (1-cos (z.im*t)) + z.re*t := by
  have u : 0 ≤ 1 - exp (-z.re*t) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
  simp only [Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_im, Complex.ofReal_re, mul_zero, neg_zero, sub_zero, zero_add,
    neg_mul z.im, cos_neg]
  nlinarith [mul_le_mul_of_nonneg_left (cos_le_one (z.im*t)) u, add_one_le_exp (-z.re*t)]

private lemma integrable_sting (y : ℝ) : IntegrableOn (sting y) (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi (0:ℝ)).mul_const (|y|/2)).mono'
    (by unfold sting; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht : 0 < t := ht
  have h := le_of_abs_le (abs_cos_sub_cos_le 0 (y*t))
  rw [cos_zero, zero_sub, abs_neg, abs_mul, abs_of_pos ht] at h
  rw [Real.norm_of_nonneg (sting_nonneg _ ht.le)]
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ exp (-t) / (2*t) by positivity)).trans ?_
  exact le_of_eq (by field_simp)

private lemma small (z : ℂ) (hz : 0 < z.re) {t : ℝ} (ht : 0 < t) :
    (gammaNoise z t + Complex.exp (-z*t)).re ≤ sting z.im t + exp (-t) * (z.re/2) := by
  rw [shake z ht, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re,
    div_eq_mul_one_div]
  refine (mul_le_mul (oscill z hz ht) (rate ht)
      (one_div_nonneg.mpr (sub_nonneg.mpr (one_lt_exp_iff.mpr (by positivity)).le))
      (add_nonneg (sub_nonneg.mpr (cos_le_one _)) (mul_nonneg hz.le ht.le))).trans ?_
  refine le_of_eq ?_
  unfold sting
  field_simp

lemma gamma_bound (z : ℂ) (hz : 0 < z.re) (hz' : z.re ≤ 3/2) :
    (logDeriv Complex.Gammaℝ z).re ≤ fee z.im := by
  have hw : (-z).re < 0 := by simpa using hz
  have i := integrableOn_gammaNoise hz
  have j := integrableOn_exp_mul_complex_Ioi hw 0
  have k := integrable_sting z.im
  have l := (integrableOn_exp_neg_Ioi (0:ℝ)).mul_const (z.re/2)
  have h := integral_mono_ae (i.add j).re (k.add l) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact small z hz ht)
  rw [integral_re (i.add j)] at h
  simp only [Pi.add_apply] at h
  rw [integral_add i j, integral_add k l,
      integral_mul_const, integral_exp_neg_Ioi_zero, integral_exp_mul_complex_Ioi hw] at h
  simp only [RCLike.re_to_complex, Complex.ofReal_zero,mul_zero, Complex.exp_zero, neg_div_neg_eq,
    one_div, Complex.add_re, Complex.inv_re] at h
  rw [logDeriv_Gammaℝ_eq_integral hz, Complex.add_re, fee]
  linarith [anchor, div_nonneg hz.le (Complex.normSq_nonneg z)]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

private lemma arch_bound (r : Irr Gal(K/ℚ)) (y : ℝ) :
    (archLogDeriv r (P1.center y)).re ≤ r.artin.logConductor/2 + r.d * fee y := by
  have v : (P1.center y).re = 1/2 := by simp [P1.center]
  have h0 := gamma_bound (P1.center y) (by rw [v]; norm_num) (by rw [v]; norm_num)
  have h1 := gamma_bound (P1.center y + 1) (by norm_num [v]) (by norm_num [v])
  have u : (P1.center y).im = y := by simp [P1.center]
  simp only [Complex.add_im,u, Complex.one_im, add_zero] at h0 h1
  have hd : r.artin.dPlus + r.artin.dMinus = r.d := by simp [ArtinRep.dPlus_add_dMinus]
  unfold archLogDeriv archLD
  rw [← hd,Nat.cast_add,add_mul,← add_assoc]
  simp
  gcongr

namespace Pair

variable (b : Pair) (g : Gal(K/ℚ))

private def face (r : Irr Gal(K/ℚ)) (y : ℝ) :=
  b.rho g r y * (archLogDeriv r (P1.center y)).re

private def charge (r : Irr Gal(K/ℚ)) (y : ℝ) :=
  b.rho g r y * (r.artin.logConductor/2)

private lemma face_integral :
    Integrable (fun y => ∑ r, face b g r y) ∧
      yTerm K (b.test g) = ∫ y, ∑ r, face b g r y := by
  have hi (r) : Integrable (face b g r) := by
    unfold face rho
    simp_rw [div_mul_eq_mul_div]
    exact ((b.bv g).integrable_yTerm r).div_const _
  constructor
  · exact integrable_finsetSum _ (fun _ _ => hi _)
  · rw [integral_finsetSum _ (fun _ _ => hi _)]
    simp only [yTerm,face,rho,div_mul_eq_mul_div,integral_div]

local notation "nK" => (Nat.card Gal(K/ℚ) : ℝ)

private lemma charge_integral :
    Integrable (fun y => ∑ r, charge b g r y) ∧
      (∫ y, ∑ r, charge b g r y) =
        (b.a / nK^2) * log |(NumberField.discr K : ℝ)| := by
  have hi (r) : Integrable (charge b g r) :=
    (b.rho_integrable g r).mul_const _
  constructor
  · exact integrable_finsetSum _ (fun _ _ => hi _)
  · rw [integral_finsetSum _ (fun _ _ => hi _), ← ArtinRep.sum_logConductor, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [charge, integral_mul_const, integral_rho]
    ring

public lemma completion :
    nK * yTerm K (b.test g) ≤
      b.a * (log |(NumberField.discr K : ℝ)| / nK) + 1 := by
  have hi := (charge_integral b g).1
  have h : yTerm K (b.test g) ≤ ∫ y, (∑ r, charge b g r y) + b.bulk g y * fee y := by
    rw [(face_integral b g).2]
    refine integral_mono (face_integral b g).1 (hi.add (b.fee_integrable g)) (fun y => ?_)
    simp only [bulk, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    unfold face charge
    exact (mul_le_mul_of_nonneg_left (arch_bound r y) (b.rho_nonneg ..)).trans_eq (by ring)
  rw [integral_add hi (b.fee_integrable g), (charge_integral b g).2] at h
  have : 0 < nK := size_pos
  refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl (b.fee_budget g))) this.le).trans_eq ?_
  field_simp

end Pair
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime
