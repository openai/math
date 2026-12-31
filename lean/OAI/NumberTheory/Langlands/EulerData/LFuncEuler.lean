module

public import OAI.NumberTheory.Langlands.LocalEulerFactors
public import OAI.NumberTheory.Langlands.LFuncPrimes
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Convergence and logarithmic derivative of the Euler product

Assuming `D.HasGrowth a`, this file proves convergence, holomorphy and nonvanishing
for `a + 1 < re s`, with bounds on smaller half-planes. We also prove the Dirichlet
series expressions for the logarithm and logarithmic derivative in this domain.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K]
variable (D : EulerData K) (s : ℂ) (p : FinPlace K × ℕ+)

/-- Series term of the logarithm. -/
def logTerm : ℂ :=
  D.coeff p * Complex.exp (-s * primeTimeK p) / (p.2 : ℕ)

/-- Series term of the **negative** logarithmic derivative. -/
def vonMangoldtTerm : ℂ :=
  p.1.logNorm * D.coeff p * Complex.exp (-s * primeTimeK p)

/-- Logarithm of the Euler product. -/
def logEuler (z : ℂ) : ℂ := ∑' p, D.logTerm z p

lemma norm_logTerm :
    ‖D.logTerm s p‖ =
      ‖D.coeff p‖ * Real.exp (-s.re * primeTimeK p) / (p.2 : ℕ) := by
  simp [logTerm, Complex.norm_exp]

lemma norm_logTerm_eq (z : ℂ) :
    ‖D.logTerm s p‖ =
      Real.exp ((z.re - s.re) * primeTimeK p) * ‖D.logTerm z p‖ := by
  rw [norm_logTerm, norm_logTerm, ← mul_div_assoc, mul_left_comm, ← Real.exp_add]
  ring_nf

lemma norm_logTerm_le {s z : ℂ} (h : z.re ≤ s.re) :
    ‖D.logTerm s p‖ ≤
      Real.exp ((z.re - s.re) * Real.log 2) * ‖D.logTerm z p‖ := by
  rw [D.norm_logTerm_eq s p z]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (log_two_le_primeTimeK p) (by linarith)

lemma vonMangoldtTerm_eq :
    D.vonMangoldtTerm s p = primeTimeK p * D.logTerm s p := by
  have : ((p.2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.2.ne'
  simp only [vonMangoldtTerm, logTerm, primeTimeK, Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp

lemma norm_vonMangoldtTerm :
    ‖D.vonMangoldtTerm s p‖ = primeTimeK p * ‖D.logTerm s p‖ := by
  rw [vonMangoldtTerm_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (primeTimeK_pos p).le]

lemma norm_logTerm_antitone {s z : ℂ} (h : z.re ≤ s.re) :
    ‖D.logTerm s p‖ ≤ ‖D.logTerm z p‖ := by
  rw [norm_logTerm, norm_logTerm]
  have := primeTimeK_pos p
  gcongr

lemma norm_vonMangoldtTerm_antitone {s z : ℂ} (h : z.re ≤ s.re) :
    ‖D.vonMangoldtTerm s p‖ ≤ ‖D.vonMangoldtTerm z p‖ := by
  rw [norm_vonMangoldtTerm, norm_vonMangoldtTerm]
  exact mul_le_mul_of_nonneg_left (D.norm_logTerm_antitone p h) (primeTimeK_pos p).le

lemma hasDerivAt_logTerm :
    HasDerivAt (fun z ↦ D.logTerm z p) (-D.vonMangoldtTerm s p) s := by
  rw [vonMangoldtTerm_eq]
  unfold logTerm
  convert! ((((hasDerivAt_id' s).neg.mul_const (primeTimeK p : ℂ)).cexp).const_mul
    (D.coeff p)).div_const (p.2 : ℕ) using 1
  simp only [Pi.neg_apply]
  ring

namespace HasGrowth

variable {D s} {a : ℝ}

lemma summable_rpow_norm_logTerm (h : D.HasGrowth a) (hs : a + 1 < s.re) (b : ℝ) :
    Summable (fun p ↦ primeTimeK p ^ b * ‖D.logTerm s p‖) := by
  obtain ⟨n, hn⟩ := h.exists_bound_coeff
  have hs' : a - s.re < -1 := by linarith
  refine Summable.of_nonneg_of_le (fun p ↦ by have := primeTimeK_pos p; positivity) ?_
    ((summable_rpow_exp_primeTimeK K hs' b).mul_left (n : ℝ))
  intro p
  have := primeTimeK_pos p
  rw [norm_logTerm, mul_left_comm (n : ℝ), sub_eq_add_neg, add_mul, Real.exp_add, ← mul_assoc (n : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (div_le_self (by positivity) ?_) ?_
  · exact_mod_cast (show 1 ≤ (p.2 : ℕ) from p.2.2)
  gcongr
  exact hn p

lemma summable_logTerm (h : D.HasGrowth a) (hs : a + 1 < s.re) :
    Summable (D.logTerm s) := by
  simpa [summable_norm_iff] using h.summable_rpow_norm_logTerm hs 0

lemma summable_vonMangoldtTerm (h : D.HasGrowth a) (hs : a + 1 < s.re) :
    Summable (D.vonMangoldtTerm s) := by
  apply summable_norm_iff.mp
  simpa [norm_vonMangoldtTerm] using h.summable_rpow_norm_logTerm hs 1

lemma hasSum_logTerm (h : D.HasGrowth a) (hs : a + 1 < s.re) :
    HasSum (D.logTerm s) (D.logEuler s) :=
  (h.summable_logTerm hs).hasSum

lemma hasDerivAt_logEuler (h : D.HasGrowth a) (hs : a + 1 < s.re) :
    HasDerivAt D.logEuler (-(∑' p, D.vonMangoldtTerm s p)) s := by
  obtain ⟨b, hb, hbs⟩ := exists_between hs
  have hc : Convex ℝ {z : ℂ | b < z.re} := convex_halfSpace_gt Complex.reLm.isLinear b
  have ho := isOpen_lt (continuous_const (y := b)) Complex.continuous_re
  have hu := (h.summable_vonMangoldtTerm (s := b) hb).norm
  rw [← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected hu ho hc.isPreconnected
    (fun p z _ ↦ D.hasDerivAt_logTerm z p) ?_ hbs (h.summable_logTerm hs) hbs
  intro p z hz
  rw [norm_neg]
  exact D.norm_vonMangoldtTerm_antitone _ (le_of_lt hz)

lemma analyticAt_logEuler (h : D.HasGrowth a) (hs : a + 1 < s.re) :
    AnalyticAt ℂ D.logEuler s := by
  have hd : DifferentiableOn ℂ D.logEuler {z | a + 1 < z.re} :=
    fun _ hz ↦ (h.hasDerivAt_logEuler hz).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs))

lemma norm_logEuler_le_exp (h : D.HasGrowth a) {b : ℝ} (hb : a + 1 < b) (hs : b ≤ s.re) :
    ‖D.logEuler s‖ ≤
      Real.exp ((b - s.re) * Real.log 2) * ∑' p, ‖D.logTerm b p‖ := by
  have h₁ := (h.summable_logTerm (hb.trans_le hs)).norm
  refine (norm_tsum_le_tsum_norm h₁).trans ?_
  rw [← tsum_mul_left]
  exact h₁.tsum_le_tsum (fun p ↦ D.norm_logTerm_le p (z := b) hs)
    ((h.summable_logTerm (s := b) hb).norm.mul_left _)

lemma norm_logEuler_le (h : D.HasGrowth a) {b : ℝ} (hb : a + 1 < b) (hs : b ≤ s.re) :
    ‖D.logEuler s‖ ≤ ∑' p, ‖D.logTerm b p‖ :=
  (h.norm_logEuler_le_exp hb hs).trans (mul_le_of_le_one_left (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
      (Real.log_pos (by norm_num)).le)))

lemma tendsto_logEuler (h : D.HasGrowth a) :
    Tendsto D.logEuler (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨b, hb⟩ := exists_gt (a + 1)
  have ht : Tendsto (fun z : ℂ ↦ b - z.re) (comap Complex.re atTop) atBot :=
    tendsto_atBot.mpr fun c ↦ (tendsto_comap.eventually (eventually_ge_atTop (b - c))).mono
      fun _ hz ↦ sub_le_comm.mp hz
  have he := Real.tendsto_exp_atBot.comp
    (ht.atBot_mul_const (Real.log_pos (by norm_num : (1:ℝ) < 2)))
  apply squeeze_zero_norm' ((tendsto_comap.eventually (eventually_ge_atTop b)).mono
    fun z hz ↦ h.norm_logEuler_le_exp hb hz)
  simpa using he.mul_const (∑' p, ‖D.logTerm b p‖)

end HasGrowth

lemma exp_neg_mul_primeTimeK :
    Complex.exp (-s * primeTimeK p) = ((p.1.q : ℂ) ^ (-s)) ^ (p.2 : ℕ) := by
  have h : (p.1.q : ℂ) ≠ 0 := by exact_mod_cast p.1.q_pos.ne'
  simp only [primeTimeK, FinPlace.logNorm, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_log (Nat.cast_nonneg _)]
  rw [Complex.cpow_def_of_ne_zero h, ← Complex.exp_nat_mul]
  ring_nf

lemma logTerm_eq :
    D.logTerm s p =
      ((D.roots p.1).map fun a ↦ (a * (p.1.q : ℂ) ^ (-s)) ^ (p.2 : ℕ)).sum / (p.2 : ℕ) := by
  simp only [logTerm, coeff, exp_neg_mul_primeTimeK, mul_pow, Multiset.sum_map_mul_right]

/-- The power series identity giving the logarithm of an Euler factor. -/
lemma hasSum_log_local (A : Multiset ℂ) (x : ℂ) (h : ∀ a ∈ A, ‖a * x‖ < 1) :
    ∃ L : ℂ,
      HasSum (fun n : ℕ+ ↦ (A.map fun a ↦ (a * x) ^ (n : ℕ)).sum / (n : ℕ)) L ∧
      Complex.exp L = (A.map fun a ↦ 1 - a * x).prod⁻¹ := by
  induction A using Multiset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp⟩
    simp
  | cons a A ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h
    obtain ⟨L, hL, he⟩ := ih h.2
    have hsum : HasSum (fun n : ℕ+ ↦ (a * x) ^ (n : ℕ) / (n : ℕ)) (-Complex.log (1 - a * x)) := by
      refine (hasSum_subtype_iff_of_support_subset (f := fun n : ℕ ↦ (a * x) ^ n / n)
        (s := {n | 0 < n}) ?_).mpr
        (Complex.hasSum_taylorSeries_neg_log h.1)
      rintro (_|n) hn
      · simp at hn
      · exact Nat.zero_lt_succ _
    refine ⟨-Complex.log (1 - a * x) + L, ?_, ?_⟩
    · simpa [add_div] using hsum.add hL
    · have hne : 1 - a * x ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne norm (by simpa using h.1.ne'))
      rw [Complex.exp_add, Complex.exp_neg, Complex.exp_log hne, he,
        Multiset.map_cons, Multiset.prod_cons, mul_inv]

namespace HasGrowth

variable {D s} {a : ℝ}

lemma localFinite_hasSum_logTerm (h : D.HasGrowth a) (hs : a < s.re) (v : FinPlace K) :
    ∃ L, HasSum (fun n ↦ D.logTerm s (v,n)) L ∧ Complex.exp L = D.localFinite v s := by
  simp only [logTerm_eq, localFinite_apply]
  refine hasSum_log_local _ _ fun x hx ↦ ?_
  have hq : (0 : ℝ) < v.q := by exact_mod_cast v.q_pos
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos v.q_pos, Complex.neg_re,
    Real.rpow_neg hq.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
  exact h.norm_lt hs v x hx

lemma hasProd_exp_logEuler (h : D.HasGrowth a) (hs : a + 1 < s.re) :
    HasProd (fun v ↦ D.localFinite v s) (Complex.exp (D.logEuler s)) := by
  have hs' : a < s.re := by linarith
  choose L hL he using fun v ↦ h.localFinite_hasSum_logTerm hs' v
  exact ((h.hasSum_logTerm hs).prod_fiberwise hL).cexp.congr_fun fun v ↦ (he v).symm

lemma eulerProduct_eq (h : D.HasGrowth a) (hs : a + 1 < s.re) :
    D.eulerProduct s = Complex.exp (D.logEuler s) :=
  (h.hasProd_exp_logEuler hs).tprod_eq

lemma hasProd (h : D.HasGrowth a) (hs : a + 1 < s.re) :
    HasProd (fun v ↦ D.localFinite v s) (D.eulerProduct s) := by
  rw [h.eulerProduct_eq hs]
  exact h.hasProd_exp_logEuler hs

lemma eulerProduct_ne_zero (h : D.HasGrowth a) (hs : a + 1 < s.re) :
    D.eulerProduct s ≠ 0 := by rw [h.eulerProduct_eq hs]; exact Complex.exp_ne_zero _

lemma eventuallyEq_eulerProduct (h : D.HasGrowth a) (hs : a + 1 < s.re) :
    D.eulerProduct =ᶠ[𝓝 s] fun z ↦ Complex.exp (D.logEuler z) :=
  (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)).mono
    fun _ ↦ h.eulerProduct_eq

lemma analyticAt_eulerProduct (h : D.HasGrowth a) (hs : a + 1 < s.re) :
    AnalyticAt ℂ D.eulerProduct s :=
  (h.analyticAt_logEuler hs).cexp.congr (h.eventuallyEq_eulerProduct hs).symm

lemma hasSum_neg_logDeriv (h : D.HasGrowth a) (hs : a + 1 < s.re) :
    HasSum (D.vonMangoldtTerm s) (-logDeriv D.eulerProduct s) := by
  have hd := (h.hasDerivAt_logEuler hs).cexp.congr_of_eventuallyEq
    (h.eventuallyEq_eulerProduct hs)
  rw [logDeriv_apply, hd.deriv, h.eulerProduct_eq hs, mul_div_cancel_left₀ _
    (Complex.exp_ne_zero _), neg_neg]
  exact (h.summable_vonMangoldtTerm hs).hasSum

lemma tendsto_eulerProduct (h : D.HasGrowth a) :
    Tendsto D.eulerProduct (comap Complex.re atTop) (𝓝 1) := by
  rw [← Complex.exp_zero]
  exact h.tendsto_logEuler.cexp.congr'
    ((tendsto_comap.eventually (eventually_gt_atTop (a+1))).mono
      fun _ hz ↦ (h.eulerProduct_eq hz).symm)

lemma exists_bound_eulerProduct (h : D.HasGrowth a) {b : ℝ} (hb : a + 1 < b) :
    ∃ C : ℝ, ∀ s : ℂ, b ≤ s.re → ‖D.eulerProduct s‖ ≤ C ∧
      ‖(D.eulerProduct s)⁻¹‖ ≤ C ∧ ‖logDeriv D.eulerProduct s‖ ≤ C := by
  let M := Real.exp (∑' p, ‖D.logTerm b p‖)
  let N := ∑' p, ‖D.vonMangoldtTerm b p‖
  refine ⟨max M N, fun z hz ↦ ?_⟩
  have hz' := hb.trans_le hz
  rw [h.eulerProduct_eq hz', ← Complex.exp_neg, Complex.norm_exp, Complex.norm_exp]
  refine ⟨le_max_of_le_left ?_, le_max_of_le_left ?_, le_max_of_le_right ?_⟩
  · exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (h.norm_logEuler_le hb hz))
  · exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
      (by rw [norm_neg]; exact h.norm_logEuler_le hb hz))
  · rw [← norm_neg, ← (h.hasSum_neg_logDeriv hz').tsum_eq]
    have hu := (h.summable_vonMangoldtTerm hz').norm
    exact (norm_tsum_le_tsum_norm hu).trans (hu.tsum_le_tsum
      (fun p ↦ D.norm_vonMangoldtTerm_antitone p (z := b) hz)
      (h.summable_vonMangoldtTerm (s := b) hb).norm)

end HasGrowth
end OAI.NumberTheory.Langlands.EulerData
