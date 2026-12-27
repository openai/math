module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Xi
public import Mathlib.NumberTheory.NumberField.DedekindZeta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Boundary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Analysis.SpecialFunctions.Stirling


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Arithmetic

open NumberField Common Common.ArtinRep P1 P1.MFunc Filter
open scoped Real Topology

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

/-- Dedekind zetas agree (on Re > 1). -/
def SameZeta : Prop := ∀ s : ℂ, 1 < s.re → dedekindZeta K s = dedekindZeta L s

abbrev perm := (triv K).coind ℚ

/-- Completed Dedekind zeta with poles cleared. -/
abbrev completed := xi (perm K)

/-- Meromorphic continuation of the finite-prime function. -/
def continued := continuation (dedekindZeta K)

private abbrev p := (perm K).dPlus
private abbrev q := (perm K).dMinus
private abbrev c := (perm K).logConductor

private lemma completed_eq (s : ℂ) (hs : 1 < s.re) :
    completed K s = (s*(s-1))^1 * arch (p K) (q K) (c K) s * dedekindZeta K s := by
  let := Places.canonical K
  rw [← triv_L _ hs, ← invDim_triv (K := K)]
  exact xi_coind_right _ s hs

lemma matches_continued : Matches (dedekindZeta K) (continued K) := by
  rw [continued, continuation_eq (finite_matches (completed_eq K))]
  exact finite_matches (completed_eq K)

lemma continued_ord {s : ℂ} (hs : InStrip s) :
    (continued K).ord s = (completed K).ord s := by
  have h : s ≠ 1 := by rintro rfl; simp [InStrip] at hs
  rw [continued, finite_ord (completed_eq K) hs.1, _root_.ite_eq_right h, Nat.cast_zero, sub_zero]

lemma sameZeta_iff_continued :
    SameZeta K L ↔ continued K = continued L := by
  constructor
  · intro h
    exact ext_right fun s hs => by rw [matches_continued K s hs, matches_continued L s hs, h s hs]
  · intro h s hs
    rw [← matches_continued K s hs, ← matches_continued L s hs, h]

private lemma zne {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  let := Places.canonical K
  rw [← triv_L K hs]
  exact euler_ne _ hs

private lemma zlim : Tendsto (fun x : ℝ => dedekindZeta K x) atTop (𝓝 1) := by
  have h := LSeries.tendsto_atTop
    ((dedekind_summable K (s := 2) (by norm_num)).abscissaOfAbsConv_le.trans_lt
      (EReal.coe_lt_top _))
  have h1 : Nat.card {I : Ideal (𝓞 K) // I.absNorm = 1} = 1 := by
    simp [Ideal.absNorm_eq_one_iff]
  rwa [h1, Nat.cast_one] at h

private lemma exponential {f : MFunc} (hf : f.Had) (h : ∀ s, f.ord s = 0) :
    ∃ A B : ℂ, A ≠ 0 ∧ ∀ s, f s = A * Complex.exp (B * s) := by
  let B := logDeriv f 3
  have ha (s) : AnalyticAt ℂ f s := MFunc.analyticAt (h s)
  have hne (s) : f s ≠ 0 := ord_zero.mp (h s)
  have hd (s) : deriv f s = B * f s := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (f := deriv f) (g := fun z => B * f z)
      (fun z _ => (ha z).deriv) (fun z _ => analyticAt_const.mul (ha z))
      isPreconnected_univ (Set.mem_univ (3 : ℂ)) _ (Set.mem_univ s)
    filter_upwards [(Complex.continuous_re.tendsto 3).eventually
      (lt_mem_nhds (show 2 < (3 : ℂ).re by norm_num))] with z hz
    have e := (hf.hasSum (z := z) (.inl hz.le) (w := 3) (by left; norm_num)).tsum_eq
    simp only [h, Int.cast_zero, zero_mul, tsum_zero] at e
    exact (div_eq_iff (hne z)).mp (sub_eq_zero.mp e.symm)
  have hc (s : ℂ) : HasDerivAt (fun z => f z / Complex.exp (B*z)) 0 s := by
    convert! ((ha s).differentiableAt.hasDerivAt).div
      (((hasDerivAt_id' s).const_mul B).cexp) (Complex.exp_ne_zero _) using 1
    rw [hd]; ring
  refine ⟨f 0, B, hne 0, fun s => ?_⟩
  apply (div_eq_iff (Complex.exp_ne_zero _)).mp
  simpa using is_const_of_deriv_eq_zero (fun z => (hc z).differentiableAt)
    (fun z => (hc z).deriv) s 0

private lemma had_ratio (h : ∀ s, (completed K).ord s = (completed L).ord s) :
    ∃ A B : ℂ, A ≠ 0 ∧ ∀ s, completed K s = (A * Complex.exp (B*s)) * completed L s := by
  have hz (s) : (completed K / completed L).ord s = 0 := by rw [ord_div, h, sub_self]
  obtain ⟨A, B, ha, he⟩ := exponential ((xi_had _).div (xi_had _)) hz
  refine ⟨A, B, ha, fun s => ?_⟩
  rw [← he, ← mul_apply_left (hz s), div_mul_cancel]

open Real

private def leading (x : ℝ) := x * log x - (1 + log π) * x

private lemma unique_log {a b c d : ℝ} (h : Tendsto (fun n : ℕ =>
    a * leading n + b * n + c * log n) atTop (𝓝 d)) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp hx
  have h₁ : Tendsto (fun n : ℕ => a * log n) atTop (𝓝 (a * (1 + log π) - b)) := by
    have hlog : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hx
    have g := ((h.div_atTop hx).sub (hlog.const_mul c)).add_const (a * (1 + log π) - b)
    rw [mul_zero, sub_zero, zero_add] at g
    refine g.congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop 0)] with n hn
    simp only [leading]
    field_simp
    ring
  have aux {x y : ℝ} (t : Tendsto (fun n : ℕ => x * log n) atTop (𝓝 y)) :
      x = 0 ∧ y = 0 := by
    have hx : x = 0 := by
      apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (t.div_atTop hl)
      filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
      exact (mul_div_cancel_right₀ _ hn.ne').symm
    simp only [hx, zero_mul] at t
    exact ⟨hx, tendsto_nhds_unique t tendsto_const_nhds⟩
  obtain ⟨rfl, hb⟩ := aux h₁
  simp at hb
  subst b
  simp only [zero_mul, zero_add] at h
  exact ⟨rfl, rfl, (aux h).1⟩

private lemma log_gamma (n : ℕ) (hn : 0 < n) :
    log ‖Complex.Gamma n‖ = n * log n - n - log n / 2 +
      (log (Stirling.stirlingSeq n) + log 2 / 2) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : Complex.Gamma n = (n.factorial : ℂ) / n := by
    rw [eq_div_iff hnc, mul_comm, ← Complex.Gamma_add_one _ hnc,
      Complex.Gamma_nat_eq_factorial]
  rw [he, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    Stirling.log_stirlingSeq_formula, Real.log_mul, Real.log_div, Real.log_div, log_exp]
  · ring
  all_goals positivity

private lemma ln_mul {a b : ℂ} (h : a * b ≠ 0) :
    log ‖a * b‖ = log ‖a‖ + log ‖b‖ := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]

private lemma log_r (n : ℕ) (hn : 0 < n) :
    log ‖Complex.Gammaℝ (2 * n)‖ = leading n - log n / 2 +
      (log (Stirling.stirlingSeq n) + log 2 / 2) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hr : Complex.Gammaℝ (2 * n) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp; positivity)
  rw [Complex.Gammaℝ_def] at *
  rw [ln_mul hr, mul_div_cancel_left₀ _ two_ne_zero, log_gamma n hn,
    Complex.norm_cpow_eq_rpow_re_of_pos pi_pos, log_rpow pi_pos]
  simp [leading]
  ring

private lemma log_c (n : ℕ) (hn : 0 < n) :
    log ‖Complex.Gammaℝ (2 * n)‖ + log ‖Complex.Gammaℝ (2 * n + 1)‖ =
      2 * leading n - log n / 2 + (log (Stirling.stirlingSeq (2*n)) + log 2) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hr : Complex.Gammaℝ (2*n) * Complex.Gammaℝ (2*n+1) ≠ 0 := by
    apply mul_ne_zero <;> apply Complex.Gammaℝ_ne_zero_of_re_pos <;> simp <;> positivity
  rw [← ln_mul hr]
  rw [Complex.Gammaℝ_mul_Gammaℝ_add_one, Complex.Gammaℂ_def] at *
  have hg := log_gamma (2*n) (by positivity)
  push_cast at hg
  rw [ln_mul hr, ln_mul (mul_ne_zero_iff.mp hr).1, hg,
    show (2 : ℂ)*π = ↑(2 * π : ℝ) by simp,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), log_rpow (by positivity),
    Real.log_mul, Real.log_mul]
  · simp [leading]
    ring
  all_goals positivity

private def profile (x : ℝ) :=
  (p K + q K : ℝ) * leading x + c K * x - (p K : ℝ) / 2 * log x

private lemma log_arch :
    ∃ d, Tendsto (fun n : ℕ =>
      log ‖arch (p K) (q K) (c K) (2 * n)‖ - profile K n) atTop (𝓝 d) := by
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have hc : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ _; omega) tendsto_id
  refine ⟨_, (((h.add_const (log 2/2)).const_mul (p K - q K : ℝ)).add
    (((h.comp hc).add_const (log 2)).const_mul (q K : ℝ))).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ha := arch_ne (p K) (q K) (c K) (s := 2 * n) (by simp; positivity)
  simp only [arch, profile, Function.comp_apply] at *
  rw [ln_mul ha, ln_mul (mul_ne_zero_iff.mp ha).1, Complex.norm_exp, log_exp,
    norm_pow, norm_pow, Real.log_pow, Real.log_pow,
    eq_sub_of_add_eq' (log_c n hn), log_r n hn]
  simp
  ring

private def bare (s : ℂ) := arch (p K) (q K) (c K) s * dedekindZeta K s

private lemma bare_ne {s : ℂ} (hs : 1 < s.re) : bare K s ≠ 0 :=
  mul_ne_zero (arch_ne _ _ _ (by linarith)) (zne K hs)

private lemma log_bare :
    ∃ d, Tendsto (fun n : ℕ => log ‖bare K (2*n)‖ - profile K n) atTop (𝓝 d) := by
  obtain ⟨d, hd⟩ := log_arch K
  have hn : Tendsto (fun n : ℕ => (2:ℝ) * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  refine ⟨_, (hd.add ((((zlim K).comp hn).norm).log (by simp))).congr' ?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 1)] with n hv
  have h := bare_ne K (s := 2*n) (by simpa)
  simp only [bare, Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast] at *
  rw [ln_mul h]
  ring

variable {A B : ℂ}

private lemma signature
    (h : ∀ s : ℂ, 1 < s.re → bare K s = A * Complex.exp (B*s) * bare L s) :
    p K = p L ∧ q K = q L := by
  obtain ⟨dK, hK⟩ := log_bare K
  obtain ⟨dL, hL⟩ := log_bare L
  have hun : ((p K + q K : ℝ) - (p L + q L)) = 0 ∧
      c K - c L - 2 * B.re = 0 ∧ ((p L : ℝ) - p K)/2 = 0 := by
    refine unique_log (((hL.sub hK).add_const (log ‖A‖)).congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hs : 1 < ((2:ℂ)*n).re := by simp; linarith
    have he := bare_ne K hs
    rw [h _ hs] at he ⊢
    rw [ln_mul he, ln_mul (mul_ne_zero_iff.mp he).1, Complex.norm_exp, log_exp]
    simp [profile]
    ring
  have hp : (p K : ℝ) = p L := by linarith [hun.2.2]
  have hq : (q K : ℝ) = q L := by linarith [hun.1]
  constructor
  · exact_mod_cast hp
  · exact_mod_cast hq

private lemma exp_trivial
    (h : Tendsto (fun x : ℝ => A * Complex.exp (B * x)) atTop (𝓝 1)) :
    ∀ s, A * Complex.exp (B*s) = 1 := by
  have he (y : ℝ) : Complex.exp (B*y) = 1 := by
    have g : Tendsto (fun x => A * Complex.exp (B * ↑(x+y))) atTop (𝓝 1) :=
      h.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    have m := h.mul_const (Complex.exp (B*y))
    rw [one_mul] at m
    refine tendsto_nhds_unique_of_eventuallyEq m g ?_
    filter_upwards with x
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
  have hd : HasDerivAt (fun y : ℝ => Complex.exp (B*y)) B 0 := by
    simpa using (((hasDerivAt_id' _).const_mul B).cexp.comp_ofReal (z := 0))
  simp only [he] at hd
  obtain rfl := hd.unique (hasDerivAt_const _ _)
  simp only [zero_mul, Complex.exp_zero, mul_one] at h ⊢
  exact fun _ => tendsto_nhds_unique tendsto_const_nhds h

private lemma zeta_eq
    (h : ∀ s : ℂ, 1 < s.re → bare K s = A * Complex.exp (B*s) * bare L s) :
    SameZeta K L := by
  obtain ⟨hp,hq⟩ := signature K L h
  let D : ℂ := B + ((c L : ℂ) - c K) / 2
  have he (s : ℂ) (hs : 1 < s.re) :
      dedekindZeta K s = A * Complex.exp (D*s) * dedekindZeta L s := by
    apply mul_left_cancel₀ (arch_ne (p K) (q K) (c K) (s := s) (by linarith))
    rw [← bare, h s hs]
    unfold bare arch
    rw [hp, hq]
    have eq : Complex.exp (B*s) * Complex.exp (s*c L/2) =
        Complex.exp (D*s) * Complex.exp (s*c K/2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      unfold D
      congr 1
      ring
    linear_combination
      A * Complex.Gammaℝ s ^ p L * Complex.Gammaℝ (s+1) ^ q L * dedekindZeta L s * eq
  have t : Tendsto (fun x : ℝ => A * Complex.exp (D*x)) atTop (𝓝 1) := by
    have g := (zlim K).div (zlim L) one_ne_zero
    rw [div_one] at g
    apply g.congr'
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact (div_eq_iff (zne L hx)).mpr (he x hx)
  intro s hs
  rw [he s hs, exp_trivial t, one_mul]

/-- Hadamard and Stirling: agreement of completed divisors is equivalent
to arithmetic equivalence. The divisor includes the clearing of the poles. -/
theorem sameZeta_iff :
    SameZeta K L ↔ ∀ s, (completed K).ord s = (completed L).ord s := by
  constructor
  · intro h s
    by_cases hs : InStrip s
    · rw [← continued_ord K hs, ← continued_ord L hs, (sameZeta_iff_continued K L).mp h]
    · exact (xi_outside _ hs).trans (xi_outside _ hs).symm
  intro h
  obtain ⟨A,B,_,he⟩ := had_ratio K L h
  apply zeta_eq K L (A := A) (B := B)
  intro s hs
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have eq := he s
  rw [completed_eq K s hs, completed_eq L s hs, pow_one] at eq
  apply mul_left_cancel₀ (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
  unfold bare
  linear_combination eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Arithmetic
