module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedOrder
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Mult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArtinSigned
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Boundary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.TotallyComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.RecoveryFactor

open NumberField Common ArtinRep MFunc Complex Filter Bornology
open scoped Real ComplexOrder Topology

variable (K : Type) [Field K] [NumberField K]

@[expose] def halfDegree : ℕ := Module.finrank ℚ K / 2

@[expose] def logPitch : ℝ :=
  halfDegree K * Real.log (2*π) - Real.log |(discr K : ℝ)| / 2

private def perm := (triv K).coind ℚ

def transform (s : ℂ) : ℂ :=
  (1-s^2) / 2 ^ halfDegree K * xi (perm K) (s+1/2)

private lemma ana (z) : AnalyticAt ℂ (xi (perm K)) z :=
  ord_nonneg.mp (xi_triv_nonneg K _)

lemma diff : Differentiable ℂ (transform K) :=
  fun z => (AnalyticAt.mul (by fun_prop) ((ana K _).comp (by fun_prop))).differentiableAt

lemma even : Function.Even (transform K) := by
  intro z
  rw [transform, transform, neg_sq, show -z+1/2 = 1-(z+1/2) by ring, perm, xi_triv_flip]

lemma multiplicity [IsGalois ℚ K] (r : Irr Gal(K/ℚ)) (y : ℝ) :
    mult r y ≤ analyticOrderAt (transform K) (I*y) := by
  let p (z : ℂ) := (1-z^2)/2^(halfDegree K)
  let g (z : ℂ) := z+1/2
  have hg : AnalyticAt ℂ g (I*y) := by unfold g; fun_prop
  change _ ≤ analyticOrderAt (p * (xi (perm K) ∘ g)) _
  rw [analyticOrderAt_mul (by unfold p; fun_prop) ((ana ..).comp hg),
    analyticOrderAt_comp_of_deriv_ne_zero hg (by simp [g]),
    show g (I*y) = center y from add_comm ..]
  refine le_add_left ?_
  have h : (mult r y : WithTop ℤ) ≤ meromorphicOrderAt (xi (perm K)) (center y) := by
    rw [order_eq]
    norm_cast
    simp_rw [perm, ord_combo (regular ℚ K), ← signedOrder_eq, signedOrder_center]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ r))
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast r.d_pos)
  rw [(ana ..).meromorphicOrderAt_eq] at h
  generalize analyticOrderAt (xi (perm K)) (center y) = x at h ⊢
  induction x with
  | top => simp
  | coe n => simpa using h

/-- Order ≤ 1. -/
lemma growth : ∃ C : ℝ, ∀ᶠ z in cobounded ℂ,
    ‖transform K z‖ ≤ Real.exp (C * (‖z‖ * Real.log ‖z‖)) := by
  obtain ⟨C,hC,h⟩ := xi_line_order (triv K) (by simp)
  rw [← perm] at h
  refine ⟨2 + 2*(perm K).dim + 2*C, ?_⟩
  filter_upwards [eventually_cobounded_le_norm (Real.exp 1)] with z hz
  have hz' : 2 ≤ ‖z‖ := by linarith [Real.add_one_le_exp 1]
  have hz0 : 0 < ‖z‖ := by linarith
  have hl : 1 ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le hz0).mpr hz
  rw [transform, norm_mul, norm_div]
  have poly : ‖1-z^2‖ / ‖(2:ℂ)^halfDegree K‖ ≤ Real.exp (‖z‖ + ‖z‖) := by
    refine (div_le_self (norm_nonneg _) ?_).trans ((norm_sub_le ..).trans ?_)
    · rw [norm_pow]; exact one_le_pow₀ (by norm_num)
    rw [norm_one, norm_pow, Real.exp_add]
    nlinarith [Real.add_one_le_exp ‖z‖]
  have top := (h (2*‖z‖) (by linarith)).2 (z+1/2)
    (by have := abs_le.mp (abs_re_le_norm z); constructor <;> norm_num <;> linarith)
    (by simp; linarith [abs_im_le_norm z])
  refine le_trans (mul_le_mul poly top (by positivity) (by positivity)) ?_
  rw [← Real.exp_add, Real.exp_le_exp, Real.log_mul (by norm_num) hz0.ne']
  have hzL : ‖z‖ ≤ ‖z‖ * Real.log ‖z‖ := le_mul_of_one_le_right hz0.le hl
  have h2 := Real.log_le_log (by norm_num) hz'
  nlinarith only [hzL,
    mul_le_mul_of_nonneg_left hzL hC.le,
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ((perm K).dim:ℝ) * ‖z‖)]

lemma growth' (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z in cobounded ℂ, ‖transform K z‖ ≤ Real.exp (ε*‖z‖^2) := by
  obtain ⟨C,h⟩ := growth K
  have ht : Tendsto (fun x : ℝ => C * (Real.log x / x)) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul C
  filter_upwards [h, eventually_cobounded_le_norm 1,
    (ht.comp tendsto_norm_cobounded_atTop).eventually (ge_mem_nhds hε)] with z hz hz1 h
  change C * (Real.log ‖z‖ / ‖z‖) ≤ ε at h
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)] at h
  exact hz.trans (Real.exp_le_exp.mpr (by nlinarith))

variable [IsTotallyComplex K]

private lemma degree :
    (perm K).dPlus = halfDegree K ∧ (perm K).dMinus = halfDegree K ∧
    2 * halfDegree K = Module.finrank ℚ K := by
  have e : (perm K).dPlus = (perm K).dMinus := dPlus_eq_dMinus_coind _
  have h := (perm K).dPlus_add_dMinus
  rw [show (perm K).dim = Module.finrank ℚ K by simp [perm]] at h
  unfold halfDegree; omega

lemma halfDegree_pos : 0 < halfDegree K := by
  have h := (degree K).2.2
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

private lemma factor (s : ℂ) :
    Y (perm K) s = exp (-s * logPitch K) * 2^(halfDegree K) * Gamma s ^ halfDegree K := by
  rw [Y, arch, (degree K).1, (degree K).2.1, perm, logConductor_coind_triv, mul_assoc,
    ← mul_pow, Gammaℝ_mul_Gammaℝ_add_one, Gammaℂ_def, mul_pow, mul_pow,
    show 2 * (π:ℂ) = ((2*π : ℝ) : ℂ) by simp,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by positivity)),
    ← ofReal_log (by positivity), ← exp_nat_mul]
  have e : -s * logPitch K =
      s * (Real.log |(discr K : ℝ)| : ℝ)/2 + halfDegree K * ((Real.log (2*π) : ℝ)* -s) := by
    unfold logPitch
    push_cast
    ring
  rw [e, exp_add]; ring

lemma right {z : ℂ} (hz : 1/2 < z.re) :
    transform K z = (1-z^2) * (z^2-1/4) * Gamma (z+1/2) ^ halfDegree K *
      (exp (-(z+1/2)*logPitch K) * dedekindZeta K (z+1/2)) := by
  let := Places.canonical K
  have hs : 1 < (z+1/2).re := by norm_num; linarith
  rw [transform, perm, xi_coind_right _ _ hs, invDim_triv, pow_one, triv_L K hs, ← perm,
    factor]
  field_simp
  ring

lemma positive : 0 < transform K (1/2) := by
  let := Places.canonical K
  have h := xi_coind_right (triv K)
  rw [invDim_triv] at h
  have h₁ : xi (perm K) 1 = Y (perm K) 1 * dedekindZeta_residue K :=
    trivial_at_one K (xi_triv_nonneg K _) h
  rw [transform, show (1/2:ℂ)+1/2=1 by norm_num, h₁, factor, Gamma_one, neg_one_mul,
    ← ofReal_neg, ← ofReal_exp]
  have hp : 0 < ((1-(1/2)^2)/2^halfDegree K) *
      (Real.exp (-logPitch K) * 2^halfDegree K * 1^halfDegree K * dedekindZeta_residue K) := by
    have := dedekindZeta_residue_pos K
    norm_num
    positivity
  simpa using zero_lt_real.mpr hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.RecoveryFactor
