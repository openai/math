module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Tasks
public import OAI.NumberTheory.RankCircuits.XL.Modularity
public import OAI.NumberTheory.RankCircuits.Analytic.PNT
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Atlas
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.EulerLog
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Zeta
import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence

/-!
# Analytic input to packet energy

From the seed arithmetic, modularity and prime number inputs.
The completed function used here is a particular Mellin completion;
we use the Mellin description for growth.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

namespace Elliptic

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW OAI.NumberTheory.RankCircuits.XL.Classic
open Cadence

section Growth

open Real MeasureTheory

lemma growth_right (f : ℝ → ℂ) {d K : ℝ}
    (hd : 0 < d) (hK : 0 ≤ K)
    (hf : ∀ᶠ x in atTop, ‖f x‖ ≤ K * exp (-d*x))
    (hn : mellin f 0 ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re →
      ‖mellin f (s+1)‖ ≤ exp (C + ε * ‖s‖^2) := by
  have hx : ∀ᶠ x : ℝ in atTop, (log x)^2 / (4*ε) ≤ d/2*x := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).bound
      (by positivity : 0 < 4*ε*(d/2)), eventually_ge_atTop 0] with x hx hx'
    norm_num [Real.norm_eq_abs, abs_of_nonneg hx'] at hx
    rw [div_le_iff₀ (by positivity)]
    linarith

  obtain ⟨X,hX⟩ := eventually_atTop.1
    ((eventually_gt_atTop 0).and (hf.and hx))
  have hXp := (hX X le_rfl).1
  let G (x : ℝ) := (x:ℂ)^(0-1:ℂ) • f x
  have hG : IntegrableOn G (Ioi 0) := by
    by_contra h
    exact hn (integral_undef h)
  let D := exp ((log X)^2 / (4*ε))
  let g (x : ℝ) := D * X * ‖G x‖ + K * exp (-(d/2)*x)
  have hg : IntegrableOn g (Ioi 0) :=
    (hG.norm.const_mul _).add ((integrableOn_exp_mul_Ioi
      (show -(d/2)<0 by linarith) _).const_mul _)
  have hD : 0 < D := exp_pos _
  refine ⟨∫ x in Ioi (0:ℝ), g x, fun s hs => ?_⟩
  rw [exp_add]
  have le_exp (a : ℝ) : a ≤ exp a := by linarith [add_one_le_exp a]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp _) (exp_pos _).le)
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hg.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [mem_Ioi] at hx
  rw [norm_smul, add_sub_cancel_right,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, rpow_def_of_pos hx]

  have young (L : ℝ) :
      exp (L*s.re) ≤ exp (L^2/(4*ε)) * exp (ε*‖s‖^2) := by
    rw [← exp_add, exp_le_exp]
    have hle : ε*s.re^2 ≤ ε*‖s‖^2 := by gcongr; exact Complex.re_le_norm _
    refine le_trans ?_ (add_le_add le_rfl hle)
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (L - 2*ε*s.re)]
  unfold g
  rw [add_mul]
  rcases le_total x X with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hf' : ‖f x‖ ≤ X * ‖G x‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      simp [G, Complex.cpow_neg, abs_of_pos hx, hx.ne']
    have hey : exp (log x * s.re) ≤ D * exp (ε*‖s‖^2) :=
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (log_le_log hx h) hs)).trans (young _)
    refine (mul_le_mul hey hf' (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    obtain ⟨-,hb,hb'⟩ := hX x h
    have hey : exp (log x * s.re) ≤ exp (d/2*x) * exp (ε*‖s‖^2) :=
      (young _).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hb') (exp_pos _).le)
    refine (mul_le_mul hey hb (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show -(d/2)*x = d/2*x + -d*x by ring, exp_add]
    ring

lemma growth {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2)
    (hn : completed f 0 ≠ 0)
    (hsym : ∀ s, ‖completed f (2-s)‖ = ‖completed f s‖) :
    _root_.OAI.NumberTheory.HeckeWeil.E1.SmallGrowth (fun s => completed f (s+1)) := by
  obtain ⟨c,hc,h⟩ := CuspFormClass.exp_decay_atImInfty' f
  have hN := NeZero.pos N
  have hd : 0 < √N := by positivity
  obtain ⟨K,hK,hb⟩ := (h.comp_tendsto (ray_top hd)).exists_pos
  have hf : ∀ᶠ x in atTop, ‖f (ray (√N) x)‖ ≤ K * exp (-(c / √N) * x) := by
    filter_upwards [eventually_gt_atTop 0, hb.bound] with x hx h
    simpa only [Function.comp_apply, ray_im hd hx, show -c * (x / √N) = -(c / √N) * x by ring,
      Real.norm_of_nonneg (exp_pos _).le] using h
  intro ε he
  obtain ⟨C,hC⟩ := growth_right _ (div_pos hc hd) hK.le hf hn he
  refine ⟨C, fun s => ?_⟩
  rcases le_total 0 s.re with hs|hs
  · exact hC s hs
  · rw [← hsym, show 2-(s+1) = -s+1 by ring, ← norm_neg s]
    exact hC (-s) (by simpa)

end Growth

lemma unique {E : WeierstrassCurve ℚ} {L Q : ℂ → ℂ}
    (hL : IsLFunction E L) (hQ : IsLFunction E Q) : L = Q := by
  have hu : L =ᶠ[𝓝 (2:ℂ)] Q := by
    filter_upwards [(DirSeries.half_open (3/2)).mem_nhds
      (show 3/2 < (2:ℂ).re by norm_num)] with s hs
    exact (hL.2 s hs).unique (hQ.2 s hs)
  have he := (hL.1.differentiableOn.analyticOnNhd isOpen_univ)
    |>.eqOn_of_preconnected_of_eventuallyEq
      (hQ.1.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (mem_univ _) hu
  exact funext fun _ => he (mem_univ _)

open OAI.NumberTheory.Transcendence.MixedTate.Modular UpperHalfPlane in
/-- As RankCircuits.XL.Classic.Completion, retaining growth of the
particular Mellin completion. -/
lemma exists_small {A : Atlas} (ha : A.Strong) {E : WeierstrassCurve ℚ}
    (he : ∀ p : Nat.Primes,
      (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) = A.poly p)
    (hr : EllipticRH E)
    {L : ℂ → ℂ} (hL : IsLFunction E L) :
    ∃ Λ, IsCompletion E L Λ ∧
      _root_.OAI.NumberTheory.HeckeWeil.E1.SmallGrowth (fun s => Λ (s+1)) := by
  obtain ⟨N, hn⟩ := ha
  let : NeZero N := ⟨hn.pos.ne'⟩
  obtain ⟨f, hs, hfr⟩ := hn.cusp
  change Score f A.tune at hs
  obtain ⟨w, hw, hw'⟩ : ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ fricke N f = -w • (f : ℍ → ℂ) := by
    rcases hfr with hf|hf
    · exact ⟨-1, Or.inr rfl, by simpa using hf⟩
    · exact ⟨1, Or.inl rfl, by simpa using hf⟩
  obtain ⟨hd, hf⟩ := fe (by rcases hw with rfl|rfl <;> simp) hw'
  have hQ : IsLFunction E (plain f) := by
    refine ⟨plain_diff hd, fun s hσ => ?_⟩
    rw [plain_eq hs hσ]
    unfold OAI.NumberTheory.RankCircuits.HW.localFactor
    simp_rw [he]
    exact A.euler hσ
  have hc : IsCompletion E L (completed f) := by
    refine ⟨hL, hd, ⟨N, hn.pos, fun s hσ => ?_⟩, w, hw, hf⟩
    rw [unique hL hQ, ← scale_eq]
    exact plain_complete hσ
  refine ⟨_, hc, growth f (fun h => ?_) (fun s => ?_)⟩
  · have := hr _ _ hc 0 h
    simp at this
  · rw [hf]
    rcases hw with rfl|rfl <;> simp

open Complex

def factor (c z : ℂ) : ℂ := exp (c*z) * Gamma z

lemma gamma_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gamma z := by
  refine differentiableAt_Gamma z (fun m he => ?_)
  rw [he, neg_re, natCast_re] at hz
  exact (neg_nonpos.mpr (Nat.cast_nonneg m)).not_gt hz

lemma factor_analytic (c : ℂ) : AnalyticOnNhd ℂ (factor c) {z | 0 < z.re} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) (DirSeries.half_open _)
  exact (DifferentiableAt.mul (by fun_prop) (gamma_diff hz)).differentiableWithinAt

lemma factor_ne (c : ℂ) {z : ℂ} (hz : 0 < z.re) : factor c z ≠ 0 :=
  mul_ne_zero (exp_ne_zero _) (Gamma_ne_zero_of_re_pos hz)

lemma factor_log (c : ℂ) {z : ℂ} (hz : 0 < z.re) :
    logDeriv (factor c) z = c + digamma z := by
  have hd := ((hasDerivAt_id' z).const_mul c).cexp
  unfold factor
  erw [logDeriv_mul (f := fun x => exp (c*x)) z (exp_ne_zero _) (Gamma_ne_zero_of_re_pos hz)
      hd.differentiableAt (gamma_diff hz),
    logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ (exp_ne_zero _), mul_one,
    digamma_def]

variable {E : WeierstrassCurve ℚ} {L Λ : ℂ → ℂ}


lemma normalization (hc : IsCompletion E L Λ) :
    ∃ c, ∀ z : ℂ, 0 < z.re → Λ =ᶠ[𝓝 z] factor c * L := by
  obtain ⟨N,hn,h⟩ := hc.2.2.1
  refine ⟨-log ((2*Real.pi / Real.sqrt N : ℝ) : ℂ), fun z hz => ?_⟩
  have hne : ((2*Real.pi / Real.sqrt N : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]
    positivity
  filter_upwards [(DirSeries.half_open 0).mem_nhds hz] with s hs
  rw [Pi.mul_apply, h s hs, factor, ← scale_eq, scale,
    cpow_def_of_ne_zero hne, mul_neg, neg_mul]

lemma spectral (hr : EllipticRH E) (hc : IsCompletion E L Λ)
    (hg : _root_.OAI.NumberTheory.HeckeWeil.E1.SmallGrowth (fun s => Λ (s+1)))
    {a : ℕ} (ho : analyticOrderAt L 1 = (a : ℕ∞)) :
    Spectral (fun s => Λ (s+1)) a where
  diff := hc.2.1.comp (differentiable_id.add_const _)
  symmetry := by
    obtain ⟨w,hw,h⟩ := hc.2.2.2
    refine ⟨w, by rcases hw with rfl|rfl <;> simp, fun s => ?_⟩
    rw [show -s+1 = 2-(s+1) by ring, h]
  zeros s hs := by simpa using hr _ _ hc (s+1) hs
  growth := hg

  center := by
    obtain ⟨c,hc'⟩ := normalization hc
    have hs : 0 < (1:ℂ).re := by simp
    have hf := factor_analytic c 1 hs
    have hL := (hc.1.1.differentiableOn.analyticOnNhd isOpen_univ) 1 (mem_univ _)
    change analyticOrderNatAt (Λ ∘ (fun s => s+1)) 0 = _
    rw [analyticOrderNatAt, analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp),
      zero_add, analyticOrderAt_congr (hc' _ hs), analyticOrderAt_mul hf hL,
      hf.analyticOrderAt_eq_zero.mpr (factor_ne c hs), zero_add, ho,
      ENat.toNat_natCast]

lemma complete {T : Table}
    (ht : ∀ s : ℂ, 1/2 < s.re → L (s+1) ≠ 0 ∧ logDeriv L (s+1) = -T.tone s)
    (hc : IsCompletion E L Λ) {a : ℕ} (h : Spectral (fun s => Λ (s+1)) a) :
    Completion T 0 a := by
  obtain ⟨c,hc'⟩ := normalization hc
  refine ⟨_, c.re, 1, 1, h, zero_lt_one, Or.inl rfl, fun s hs => ?_⟩
  have hz : 0 < ((s:ℂ)+1).re := by simp; linarith [hs.gt_one]
  obtain ⟨hn,hd⟩ := ht s (by simpa using (by linarith [hs.gt_one] : (1:ℝ)/2 < s))

  have hdx : logDeriv (fun s => Λ (s+1)) s = c + digamma ((s:ℂ)+1) - T.tone s := by
    rw [logDeriv_apply, deriv_comp_add_const, (hc' _ hz).deriv_eq,
      (hc' _ hz).self_of_nhds, ← logDeriv_apply]
    change logDeriv (fun z => factor c z * L z) _ = _
    erw [logDeriv_mul _ (factor_ne c hz) hn
      (factor_analytic c _ hz).differentiableAt (hc.1.1 _), factor_log c hz, hd, sub_eq_add_neg]
  rw [hdx, arch]
  simp


theorem bound (hm : XL.Modularity) (har : Arithmetic)
    {W : Curve} {a : ℕ} (h : HasOrder W a)
    (S : Set Nat.Primes) (hS : Sᶜ.Finite) :
    Coarse (fun x => ramps S (pairTrace W.tr) x + a * x^2 / 2) := by
  obtain ⟨E,hE,u,hu,L,hL,ho⟩ := h
  change IsLFunction E L at hL
  obtain ⟨A,ha,he⟩ := hm E hE
  have hr := (har E hE).2.1
  obtain ⟨Λ,hc,hg⟩ := exists_small ha he hr hL
  obtain ⟨T,hb,ht⟩ := logarithm he hL.2 (eventually_trace u hu he)
  have hspec := spectral hr hc hg ho
  simpa only [zero_mul, sub_zero] using coarse_ramps (complete ht hc hspec) hb hS

end Elliptic

public theorem provideAnalyticInput
    (hm : OAI.NumberTheory.RankCircuits.XL.Modularity) (har : OAI.NumberTheory.RankCircuits.Arithmetic)
    (hp : OAI.NumberTheory.RankCircuits.PNT.Effective) :
    AnalyticInput where
  ramps h := ⟨Scalar.bound hp, Elliptic.bound hm har h⟩

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
