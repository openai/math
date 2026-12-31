module

public import OAI.NumberTheory.Langlands.EulerData.SecondTest
public import OAI.NumberTheory.Langlands.OrderGrowth
public import OAI.NumberTheory.Langlands.LFunctionContinuation
public import OAI.NumberTheory.Langlands.Canonical

/-!
# Meromorphic continuation, divisor, functional equation and growth

First use only positive time. Applying the Laplace test from P3 gives the
second logarithmic derivative in terms of the spectrum; by convergence of
the resolvent sums for the genus-one canonical product this matches its
second logarithmic derivative. This gives continuation and the divisor
(`HasPositiveSpectrum.completion`).

Then use also the two-sided exponential test to get the functional equation
(`HasStripSpectrum.completion`). Finally apply Hadamard, etc., to package
all the conclusions of the spectral analytic theorem here.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Set Filter Complex MeasureTheory
open scoped Topology ContDiff ComplexConjugate

open MerUnits

variable {K : Type} [Field K] [NumberField K] {D : EulerData K}

private lemma from_logDeriv (hD : D.Tempered) (f : MerUnits)
    (hf : ∀ s : ℂ, 1 < s.re → f s ≠ 0 ∧ logDeriv f s = logDeriv D.raw s) :
    D.HasContinuation ∧ ∃ c, D.completed = const c * f := by
  let U := {s : ℂ | 1 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_gt reLm.isLinear _
  obtain ⟨z, hz, he⟩ := (logDeriv_eqOn_iff
    (fun s hs ↦ (hD.analyticAt_raw hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (analyticAt_of_ne_zero (hf s hs).1).differentiableAt.differentiableWithinAt)
    hU hUc.isPreconnected
    (fun s hs ↦ (hf s hs).1) (fun _ hs ↦ hD.raw_ne_zero hs)).mp (fun s hs ↦ (hf s hs).2.symm)
  let c := Units.mk0 z hz
  have hc : D.Continues (const c * f / D.infiniteFactor) := by
    refine ⟨⟨0, hD.growth⟩, ?_⟩
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (1 : ℝ))] with s hs
    rw [div_apply _ (hD.infiniteFactor_ne_zero hs), const_mul_apply]
    apply (div_eq_iff (hD.infiniteFactor_ne_zero hs)).mpr
    rw [mul_comm (D.eulerProduct s)]
    exact (he hs).symm
  refine ⟨hc.hasContinuation, c, ?_⟩
  change D.infiniteFactor * D.L = _
  rw [hc.L_eq]
  rw [mul_comm, div_mul_cancel]

variable {m : ℂ → ℕ} {b : ℝ → ℕ} {s : ℂ}

open Mellin

namespace HasPositiveSpectrum

variable (sp : D.HasPositiveSpectrum m b) (hD : D.Tempered)

include sp hD

private def Resolvent (m : ℂ → ℕ) (b : ℝ → ℕ) (P : MerUnits) : Prop :=
  ∀ s t, stripSigned m b s = 0 → stripSigned m b t = 0 →
    HasSum (fun z ↦ (stripSigned m b z : ℂ) * ((s-z)⁻¹ - (t-z)⁻¹))
      (logDeriv P s - logDeriv P t)

private lemma second_product {P : MerUnits} (hr : Resolvent m b P)
    (hs : 1 < s.re) :
    ∃ S, HasSum (fun z ↦ (stripSigned m b z : ℂ) / (s-z)^2) S ∧
         HasDerivAt (logDeriv P) (-S) s ∧
         HasDerivAt (logDeriv D.raw) (-S) s := by
  obtain ⟨S,hS,hd⟩ := deriv_of_resolvent (s := s) (f := logDeriv P)
      (c := fun z ↦ (stripSigned m b z : ℂ)) (z := id) (by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with t ht
    refine ⟨fun z hz ↦ ?_, hr _ _ (sp.right ht) (sp.right hs)⟩
    change t ≠ z
    rintro rfl
    simp [sp.right ht] at hz)
  refine ⟨S,hS,hd,?_⟩
  obtain ⟨hc,a,C,L,hb⟩ := test_ok hs (u := 2) (by norm_num)
  have ht : S = - D.trace (test s 2) := by
    apply sp.trace_bounds hD hb hc (.inl fun _ hx ↦ test_neg _ _ hx)
    refine hS.congr_fun (fun z ↦ ?_)
    by_cases hz : stripSigned m b z = 0
    · simp [hz]
    rw [laplace_two ((sp.signed_strip z hz).2.trans_lt hs), mul_one_div]
    rfl
  rw [ht, neg_neg]
  exact hD.second hs

/-- The one-sided Laplace test gives the second logarithmic derivative.
`raw` uses the full, rather than centered, conductor power (the two differ
by a nonzero constant). -/
lemma second (hs : 1 < s.re) :
    ∃ S, HasSum (fun z ↦ (stripSigned m b z : ℂ) / (s-z)^2) S ∧
         HasDerivAt (logDeriv D.raw) (-S) s := by
  obtain ⟨P,-,-,hr⟩ := canonicalProductTheorem sp.goodCount
  obtain ⟨S,hS,-,hd⟩ := sp.second_product hD hr hs
  exact ⟨S,hS,hd⟩

private lemma product :
    D.HasContinuation ∧ D.completed.ord = stripSigned m b ∧
    D.completed.QuotOrderOne ∧ Resolvent m b D.completed ∧
    ∀ s : ℂ, 1 < s.re → logDeriv D.completed s = logDeriv D.raw s := by
  obtain ⟨P,hP,hPo,hr⟩ := canonicalProductTheorem sp.goodCount
  let a := logDeriv D.raw 2 - logDeriv P 2
  let f := expLinear a * P
  have ho (s : ℂ) : f.ord s = stripSigned m b s := by simp [f, hPo]
  have hf (s : ℂ) (hs : stripSigned m b s = 0) :
      f s ≠ 0 ∧ logDeriv f s = a + logDeriv P s := by
    have hp : P s ≠ 0 := (ord_eq_zero_iff ..).mp (by rw [hPo, hs])
    have he : expLinear a s ≠ 0 := by simp [expLinear_apply]
    refine ⟨(ord_eq_zero_iff ..).mp ((ho s).trans hs), ?_⟩
    rw [MerUnits.logDeriv_mul he hp, logDeriv_expLinear]
  have h2 : 1 < (2 : ℂ).re := by norm_num
  have hd (s : ℂ) (hs : 1 < s.re) : HasDerivAt (logDeriv D.raw - logDeriv P) 0 s := by
    obtain ⟨S,-,h₁,h₂⟩ := sp.second_product hD hr hs
    simpa using h₂.sub h₁
  have hUc : Convex ℝ {s : ℂ | 1 < s.re} := convex_halfSpace_gt reLm.isLinear _
  have heq (s : ℂ) (hs : 1 < s.re) : logDeriv f s = logDeriv D.raw s := by
    rw [(hf s (sp.right hs)).2, ← eq_sub_iff_add_eq]
    exact (isOpen_lt continuous_const continuous_re).is_const_of_deriv_eq_zero
      hUc.isPreconnected
      (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hd s hs).deriv) h2 hs
  obtain ⟨hc,c,he⟩ := from_logDeriv hD f
    (fun s hs ↦ ⟨(hf s (sp.right hs)).1, heq s hs⟩)
  rw [he]
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · ext s
    simp [ho]
  · exact (quotOrderOne_const _).mul ((entireOrderOne_expLinear _).quotOrderOne.mul hP)
  · intro s t hs ht
    rw [logDeriv_const_mul, logDeriv_const_mul, (hf s hs).2, (hf t ht).2, add_sub_add_left_eq_sub]
    exact hr s t hs ht
  · intro s hs
    rw [logDeriv_const_mul]
    exact heq s hs

/-- The continuation and divisor, from positive time only. -/
lemma completion :
    D.HasContinuation ∧ D.completed.ord = stripSigned m b ∧
    D.completed.QuotOrderOne := by
  obtain ⟨hc,ho,hq,-⟩ := sp.product hD
  exact ⟨hc,ho,hq⟩

end HasPositiveSpectrum

namespace HasStripSpectrum

open Analysis.Langlands

private lemma mixed_sum (sp : D.HasStripSpectrum m b) (hD : D.Tempered)
    (hs : 1 < s.re) :
    HasSum (fun z ↦ (stripSigned m b z : ℂ) * laplace (mixed s) (z-1/2))
      (logDeriv D.completed s - logDeriv D.completed (1-s)) := by
  obtain ⟨-,-,-,hr,-⟩ := sp.positive.product hD
  refine (hr _ _ (sp.positive.right hs) (sp.positive.left hs)).congr_fun (fun z ↦ ?_)
  by_cases hz : stripSigned m b z = 0
  · simp [hz]
  rw [laplace_mixed hs (sp.positive.signed_abs z hz)]

/-- The even Laplace test `exp(-(s-1/2)|x|)` is allowed. -/
lemma trace_mixed (sp : D.HasStripSpectrum m b) (hD : D.Tempered)
    (hs : 1 < s.re) : D.TraceIdentity m b (mixed s) :=
  sp.positive.identity hD (mixed_bounds hs) (continuous_mixed s) (.inr sp)
    (sp.mixed_sum hD hs).summable

lemma completion (sp : D.HasStripSpectrum m b) (hD : D.Tempered) :
    D.HasContinuation ∧ D.completed.ord = stripSigned m b ∧
      (∃ ε, D.HasFE ε) ∧ D.completed.QuotOrderOne := by
  obtain ⟨hc,ho,hq,-,he⟩ := sp.positive.product hD
  refine ⟨hc,ho,?_,hq⟩
  -- Comparing the resolvent with the local side on the even Laplace test
  -- gives the logarithmic derivative of the reflected completion.
  obtain ⟨-,ε,hε⟩ := from_logDeriv hD ((reflect 1 D.completed).conjugate) (fun s hs ↦ by
    have hs' : 1 < (conj s).re := hs
    constructor
    · have hn : D.completed (1-conj s) ≠ 0 :=
        (ord_eq_zero_iff ..).mp (by rw [ho, sp.positive.left hs'])
      simpa using hn
    · rw [logDeriv_conjugate, logDeriv_reflect]
      have h := (sp.mixed_sum hD hs').unique (sp.trace_mixed hD hs').trace
      rw [he _ hs', hD.trace_mixed hs', starRingEnd_self_apply, sub_eq_add_neg,
        add_right_inj] at h
      rw [h, starRingEnd_self_apply])
  exact ⟨ε, hasFE_iff.mpr hε⟩

lemma analytic [Hadamard] (sp : D.HasStripSpectrum m b) (hD : D.Tempered) :
    D.AnalyticLaw (stripSigned m b) := by
  obtain ⟨hc, ho, ⟨ε, he⟩, hq⟩ := sp.completion hD
  have hq' := D.quotOrderOne_completedCentered_iff.mpr hq
  refine ⟨hc, ho, ?_, ⟨ε, he⟩, hq, hq', ?_, verticalTheorem_of_hadamard hc he hq ?_⟩
  · ext s
    rw [ord_completedCentered, ho]
  · intro Q hQ h
    exact Hadamard.entireOrderOne (hQ.quotOrderOne.mul hq') (fun s ↦ by simpa [ho] using h s)
  · rw [ho]
    exact sp.positive.poles_finite

end HasStripSpectrum

theorem stripAnalytic_of_hadamard [Hadamard] : StripAnalyticTheorem :=
  fun hD sp ↦ sp.analytic hD

end OAI.NumberTheory.Langlands.EulerData
