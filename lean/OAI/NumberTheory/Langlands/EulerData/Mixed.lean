module

public import OAI.NumberTheory.Langlands.MerLogDeriv
public import OAI.NumberTheory.Langlands.LFuncLogDeriv
public import OAI.NumberTheory.Langlands.ArchExp
public import OAI.NumberTheory.Langlands.MerUnits.CanonicalAPI
public import OAI.NumberTheory.Langlands.EulerData.Smooth

/-!
# Two-sided exponential test

This test for the functional equation also sets notation for the
one-sided test used for the divisor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Analysis.Langlands

open Set Filter Complex MeasureTheory
open scoped Topology ContDiff ComplexConjugate

/-- Mixed (two-sided) Laplace test. -/
def mixed (s : ℂ) (x : ℝ) : ℂ := exp (-(s - 1/2) * (|x| : ℝ))

lemma continuous_mixed (s : ℂ) : Continuous (mixed s) := by
  unfold mixed
  fun_prop

lemma mixed_pos (s : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    mixed s x = exp (-(s - 1/2)*x) := by
  rw [mixed, abs_of_nonneg hx]

lemma mixed_neg (s : ℂ) {x : ℝ} (hx : x ≤ 0) :
    mixed s x = exp ((s - 1/2)*x) := by
  rw [mixed, abs_of_nonpos hx, ofReal_neg, neg_mul_neg]

variable {s : ℂ}

lemma mixed_bounds (hs : 1 < s.re) :
    TestBounds (s.re - 1/2) 1 ‖s - 1/2‖ 2 (mixed s) := by
  have hn (x : ℝ) : (-(s - 1/2) * (|x| : ℝ)).re ≤ 0 := by
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (abs_nonneg _)
    simp
    linarith
  refine ⟨by linarith, (continuous_mixed s).measurable, fun x ↦ by simp [mixed, norm_exp], ?_⟩
  intro x y _ _
  apply (norm_exp_sub_exp_le (hn x) (hn y)).trans
  rw [Real.exp_zero, one_mul, ← mul_sub, norm_mul, norm_neg, ← ofReal_sub, norm_real]
  gcongr
  exact abs_abs_sub_abs_le_abs_sub ..

lemma laplace_mixed (hs : 1 < s.re) {z : ℂ} (hz : |(z-1/2).re| ≤ 1/2) :
    laplace (mixed s) (z-1/2) = (s-z)⁻¹ - (1-s-z)⁻¹ := by
  rw [laplace_eq_integral, ← integral_add_compl (s := Ioi 0) measurableSet_Ioi
    ((mixed_bounds hs).laplaceIntegrable hz).integrable, compl_Ioi]
  have hb := abs_le.mp hz
  simp at hb
  have hp : (-(s-z)).re < 0 := by simp; linarith
  have hn : 0 < (-(1-s-z)).re := by simp; linarith
  rw [setIntegral_congr_fun (g := fun x : ℝ ↦ exp (-(s-z)*x)) measurableSet_Ioi ?_,
      setIntegral_congr_fun (g := fun x : ℝ ↦ exp (-(1-s-z)*x)) measurableSet_Iic ?_,
      integral_exp_mul_complex_Ioi hp, integral_exp_mul_complex_Iic hn]
  · rw [ofReal_zero, mul_zero, mul_zero, exp_zero, neg_div_neg_eq, div_neg, one_div, one_div]
    ring
  · intro x hx
    beta_reduce
    rw [mixed_neg _ hx, smul_eq_mul, ← exp_add]
    congr 1
    ring
  · intro x hx
    beta_reduce
    rw [mixed_pos _ (le_of_lt hx), smul_eq_mul, ← exp_add]
    congr 1
    ring

variable {K : Type} [Field K] [NumberField K] (D : EulerData K)

def infiniteFactor : MerUnits := D.conductorFactor * D.archFactor

/-- Completion without continuation. -/
def raw (s : ℂ) : ℂ := D.infiniteFactor s * D.eulerProduct s

lemma primeTerm_factor (s : ℂ) (p : FinPlace K × ℕ+) {h : ℝ → ℂ} {w : ℂ}
    (he : h (primeTimeK p) = exp (-(s-1/2)*primeTimeK p) * w) :
    D.primeTerm h p = D.vonMangoldtTerm s p * w := by
  rw [primeTerm, he, primeWeightK, ofReal_mul, ofReal_exp, ofReal_div, ofReal_neg, ofReal_ofNat,
      vonMangoldtTerm, show -s * primeTimeK p = -primeTimeK p / 2 + -(s-1/2) * primeTimeK p by ring,
      exp_add]
  ring

namespace Tempered
variable {D : EulerData K}

lemma infiniteFactor_ne_zero (hD : D.Tempered) (hs : 1 < s.re) :
    D.infiniteFactor s ≠ 0 := by
  rw [infiniteFactor, MerUnits.mul_apply_left (D.conductorFactor_ne_zero s)]
  exact mul_ne_zero (D.conductorFactor_ne_zero s) (hD.archFactor_ne_zero (by linarith))

lemma raw_ne_zero (hD : D.Tempered) (hs : 1 < s.re) : D.raw s ≠ 0 :=
  mul_ne_zero (hD.infiniteFactor_ne_zero hs) (hD.growth.eulerProduct_ne_zero (by linarith))

lemma analyticAt_raw (hD : D.Tempered) (hs : 1 < s.re) :
    AnalyticAt ℂ D.raw s :=
  (MerUnits.analyticAt_of_ne_zero (hD.infiniteFactor_ne_zero hs)).mul
    (hD.growth.analyticAt_eulerProduct (by linarith))

lemma logDeriv_raw (hD : D.Tempered) (hs : 1 < s.re) :
    logDeriv D.raw s =
      Real.log D.conductor / 2 +
        (D.shifts.map (fun μ ↦ digammaℝ (s+μ))).sum - ∑' p, D.vonMangoldtTerm s p := by
  have hs' : 0 + 1 < s.re := by linarith
  have hinf := hD.infiniteFactor_ne_zero hs
  have harch := hD.archFactor_ne_zero (by linarith : 0 < s.re)
  rw [(hD.growth.hasSum_neg_logDeriv hs').tsum_eq]
  unfold raw
  rw [logDeriv_fun_mul _ hinf (hD.growth.eulerProduct_ne_zero hs')
    (MerUnits.analyticAt_of_ne_zero hinf).differentiableAt
    (hD.growth.analyticAt_eulerProduct hs').differentiableAt, infiniteFactor,
    MerUnits.logDeriv_mul (D.conductorFactor_ne_zero s) harch,
    logDeriv_conductorFactor, logDeriv_archFactor harch]
  ring

lemma half_exp (hD : D.Tempered) (hs : 1 < s.re) {h : ℝ → ℂ}
    (he : ∀ x : ℝ, 0 ≤ x → h x = exp (-(s-1/2)*x)) :
    D.half h = -logDeriv D.raw s := by
  have hp : D.primeTerm h = D.vonMangoldtTerm s := by
    ext p : 1
    simpa using D.primeTerm_factor s p (w := 1) (h := h)
      (by rw [mul_one, he _ (primeTimeK_pos p).le])
  have ha (μ : ℂ) (hμ : μ ∈ D.shifts) : archDist μ h = -digammaℝ (s+μ) := by
    rw [archDist_congr μ (g := fun x ↦ exp (-(s-1/2)*x)) he, archDist_exp,
      show 1/2+μ- -(s-1/2)=s+μ by ring]
    simp
    linarith [hD.shifts_nonneg μ hμ]
  have ha' : (D.shifts.map (fun μ ↦ archDist μ h)).sum =
      -(D.shifts.map (fun μ ↦ digammaℝ (s+μ))).sum := by
    rw [Multiset.map_congr rfl ha]
    simp
  rw [half, hp, he 0 le_rfl, ofReal_zero, mul_zero, exp_zero, ha', hD.logDeriv_raw hs]
  ring

lemma trace_mixed (hD : D.Tempered) (hs : 1 < s.re) :
    -D.trace (mixed s) = logDeriv D.raw s + conj (logDeriv D.raw (conj s)) := by
  rw [trace, hD.half_exp hs (fun _ hx ↦ mixed_pos s hx),
    hD.half_exp (s := conj s) hs _, map_neg, neg_add, neg_neg, neg_neg]
  intro x hx
  rw [mixed_neg _ (neg_nonpos.mpr hx), ← exp_conj]
  simp [map_ofNat]
  congr 1
  ring

end Tempered

namespace HasPositiveSpectrum

variable {D : EulerData K} {m : ℂ → ℕ} {b : ℝ → ℕ}
  (sp : D.HasPositiveSpectrum m b)

include sp

lemma right (hs : 1 < s.re) : stripSigned m b s = 0 := by
  by_contra h
  linarith [(sp.signed_strip s h).2]

lemma left (hs : 1 < s.re) : stripSigned m b (1-s) = 0 := by
  by_contra h
  have := (sp.signed_strip (1-s) h).1
  simp at this
  linarith

end HasPositiveSpectrum
end OAI.NumberTheory.Langlands.EulerData
