module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import OAI.NumberTheory.Langlands.EulerData.HasPositiveSpectrum.EtaSine
public import OAI.NumberTheory.Langlands.EulerData.WellDefined

/-!
# Meromorphic eta, residue and phase formula

We include global pole bounds: at most simple poles at nonpositive
even integers; in the strip variant (continuation on Re > −1),
at most a simple pole at zero there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Set Filter Complex
open scoped Topology Real ComplexConjugate

open ZetaReg EtaSeries

/-- Pole information augmenting `EtaLaw`, for any meromorphic representative. -/
def EtaBounds {ι : Type} (m : ι → ℕ) (ord : ι → ℝ) (U : Set ℂ) : Prop :=
  ∀ eta : ℂ → ℂ, Agrees m ord eta → MeromorphicOn eta U →
    ∀ u ∈ U, (meromorphicOrderAt eta u < 0) →
      meromorphicOrderAt eta u = ↑(-1 : ℤ) ∧ ∃ n : ℕ, u = -2 * n

namespace HasPositiveSpectrum

variable {K : Type} [Field K] [NumberField K] {D : EulerData K} {m : ℂ → ℕ} {b : ℝ → ℕ}
  (sp : D.HasPositiveSpectrum m b) (hD : D.Tempered)

private def S (u : ℂ) : ℂ := sin (π*u/2)

private lemma analytic_S (u : ℂ) : AnalyticAt ℂ S u := by
  unfold S
  fun_prop

private lemma deriv_S (u : ℂ) : deriv S u = cos (π*u/2) * (π/2) := by
  unfold S
  simpa using (((hasDerivAt_id' u).const_mul (π : ℂ)).div_const 2).csin.deriv

private lemma deriv_S_zero : deriv S 0 = π/2 := by rw [deriv_S]; simp

private lemma analytic_dslope {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dslope f 0) 0 := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_, hp.has_fpower_series_dslope_fslope⟩

private lemma pi_half_ne : (π : ℂ)/2 ≠ 0 :=
  div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by norm_num)

private lemma S_ne (u : ℂ) : ∀ᶠ z in 𝓝[≠] u, S z ≠ 0 := by
  refine (analytic_S u).eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun h ↦ ?_)
  have e : S = (fun _ ↦ 0) := AnalyticOnNhd.eq_of_eventuallyEq
    (fun _ _ ↦ analytic_S _) (fun _ _ ↦ analyticAt_const) h
  exact pi_half_ne (by rw [← deriv_S_zero, e]; simp)

private lemma dslope_zero_left (f : ℂ → ℂ) {u : ℂ} (hu : u ≠ 0) :
    dslope f 0 u = (f u - f 0)/u := by
  rw [dslope_of_ne f hu]
  simp [slope, div_eq_inv_mul]

private lemma deriv_dslope_S : deriv (dslope S 0) 0 = 0 := by
  have e : (fun u ↦ dslope S 0 (-u)) = dslope S 0 := by
    ext u : 1
    by_cases hu : u = 0
    · simp [hu]
    rw [dslope_zero_left _ (neg_ne_zero.mpr hu), dslope_zero_left _ hu]
    simp [S, neg_div, div_neg]
  have h := deriv_comp_neg (dslope S 0) 0
  rw [e, neg_zero] at h
  linear_combination h/2

private lemma sine_polar {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      (∀ᶠ u in 𝓝[≠] (0 : ℂ), f u / S u = (f 0 / ((π : ℂ)/2))/u + g u) ∧
      g 0 = deriv f 0 / ((π : ℂ)/2) := by
  have hn : dslope S 0 0 ≠ 0 := by rw [dslope_same, deriv_S_zero]; exact pi_half_ne
  have hd := analytic_dslope (analytic_S 0)
  let F := f / dslope S 0
  refine ⟨dslope F 0, analytic_dslope (hf.div hd hn), ?_, ?_⟩
  · filter_upwards [eventually_mem_nhdsWithin, S_ne 0] with u hu hu'
    have hu : u ≠ 0 := hu
    rw [dslope_zero_left F hu]
    unfold F
    rw [Pi.div_apply, Pi.div_apply, dslope_zero_left _ hu, dslope_same,
      deriv_S_zero, show S 0 = 0 by simp [S], sub_zero]
    field_simp [pi_half_ne]
    ring
  · unfold F
    rw [dslope_same, deriv_div hf.differentiableAt hd.differentiableAt hn,
      deriv_dslope_S, dslope_same, deriv_S_zero, mul_zero, sub_zero]
    field_simp [pi_half_ne]

private lemma pole_of_S {u : ℂ} {n : WithTop ℤ} (hu : u.re ≤ 1)
    (hs : 0 ≤ meromorphicOrderAt S u + n) (hn : n < 0) :
    n = ↑(-1 : ℤ) ∧ ∃ k : ℕ, u = -2 * k := by
  rw [(analytic_S u).meromorphicOrderAt_eq] at hs
  have h : S u = 0 := by
    by_contra h
    rw [(analytic_S u).analyticOrderAt_eq_zero.mpr h] at hs
    exact hn.not_ge (by simpa using hs)
  constructor
  · have he : deriv S u ≠ 0 := by
      rw [deriv_S]
      refine mul_ne_zero ?_ pi_half_ne
      intro he
      unfold S at h
      simpa [h, he] using sin_sq_add_cos_sq (π*u/2)
    rw [(analytic_S u).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h he] at hs
    lift n to ℤ using (ne_top_of_lt hn)
    simp at hs
    norm_cast at hn hs ⊢
    omega
  · obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp h
    have e : u = 2 * k := by
      apply mul_left_cancel₀ pi_half_ne
      linear_combination hk
    subst u
    simp at hu
    have hk : 2 * k ≤ 1 := (Int.cast_le (R := ℝ)).mp (by simpa using hu)
    exact ⟨(-k).toNat, by norm_cast; omega⟩

-- The possible residue at one in the center zeta is real.
-- Hence the imaginary-part combination is regular even there.
private lemma entire_imagPart {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : conj (g 1) = g 1) :
    ∃ f : ℂ → ℂ, (∀ u, AnalyticAt ℂ f u) ∧ ∀ u, u ≠ 1 → f u = imagPart (zeta g) u := by
  have hd (u : ℂ) : AnalyticAt ℂ (imagPart g) u :=
    ((hg.analyticAt u).sub (Mer.analyticAt_conj_conj (hg.analyticAt _))).div analyticAt_const
      (mul_ne_zero (by norm_num) I_ne_zero)
  refine ⟨dslope (imagPart g) 1, fun u ↦ ?_, fun u hu ↦ ?_⟩
  · exact ((differentiableOn_dslope univ_mem).mpr
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)).analyticAt univ_mem
  · rw [dslope_of_ne _ hu]
    simp [slope, imagPart, zeta, h]
    ring

private lemma zero_imagPart (f : ℂ → ℂ) : imagPart f 0 = (f 0).im := by
  rw [imagPart, map_zero, div_eq_iff (mul_ne_zero (by norm_num) I_ne_zero)]
  apply Complex.ext <;> simp
  ring

private lemma deriv_imagPart {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    deriv (imagPart f) 0 = (deriv f 0 - conj (deriv f 0))/(2*I) := by
  have hc : AnalyticAt ℂ (conj ∘ f ∘ conj) 0 :=
    Mer.analyticAt_conj_conj (by simpa using h)
  have hd := ((h.differentiableAt.hasDerivAt.sub hc.differentiableAt.hasDerivAt).div_const (2*I)).deriv
  rw [deriv_conj_conj] at hd
  unfold imagPart
  simpa only [Pi.sub_apply, Function.comp_apply, map_zero] using hd

private lemma det_phase {g : ℂ → ℂ} (h : AnalyticAt ℂ (zeta g) 0) :
    det g / conj (det g) =
      exp (-I * π * (deriv (imagPart (zeta g)) 0 / ((π : ℂ)/2))) := by
  rw [det, ← exp_conj, map_neg, ← exp_sub, deriv_imagPart h]
  congr 1
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

include sp hD

private lemma eta_of {U : Set ℂ} (hU : IsPreconnected U) (hu2 : 2 ∈ U)
    (hc : AnalyticOnNhd ℂ (correction m) U) :
    D.EtaLaw m im (m (1/2)) U ∧ EtaBounds m im U := by
  obtain ⟨g, hg, h1, h0, hd⟩ := sp.phase_zeta hD
  obtain ⟨f,hf,ef⟩ := entire_imagPart hg.diff (by simp [h1])
  let R (u : ℂ) := f u / S u - correction m u
  let η (u : ℂ) := if 1 < u.re then ordinate m u else R u
  have he (u : ℂ) (hu : S u ≠ 0) : η u = R u := by
    unfold η
    split
    · rename_i h
      unfold R
      rw [ef u (by rintro rfl; simp at h), sp.sine hg h, ← S, mul_div_cancel_left₀ _ hu]
      ring
    · rfl
  have ha : AnalyticAt ℂ (zeta g) 0 :=
    (hg.diff.analyticAt _).div (analyticAt_id.sub analyticAt_const) (by simp)
  have hsum : Agrees m im η := by
    intro u hu
    unfold η
    rw [ite_eq_left hu]
    exact sp.hasSum_ordinate hu
  have hm : MeromorphicOn η U := by
    intro u hu
    have hr : MeromorphicAt R u :=
      ((hf u).meromorphicAt.div (analytic_S u).meromorphicAt).sub (hc u hu).meromorphicAt
    exact hr.congr ((S_ne u).mono (fun z hz ↦ (he z hz).symm))
  obtain ⟨p,hp,hpp,hp0⟩ := sine_polar (hf 0)
  refine ⟨⟨η, p - correction m, hsum, hm,
    hp.sub (sp.analytic_correction (by norm_num)), ?_, ?_⟩, ?_⟩
  · have hr : f 0 / ((π : ℂ)/2) = D.etaResidue := by
      rw [ef 0 zero_ne_one, zero_imagPart, h0, etaResidue]
      push_cast
      ring
    filter_upwards [hpp, S_ne 0] with u hu hu'
    rw [he u hu']
    unfold R
    rw [hu, hr, add_sub_assoc, Pi.sub_apply]
  · intro ε hε
    have e : f =ᶠ[𝓝 0] imagPart (zeta g) := (eventually_ne_nhds zero_ne_one).mono ef
    rw [hd ε hε, det_phase ha, Pi.sub_apply, correction_zero, sub_zero, hp0, e.deriv_eq]
  · intro eta hs hmeta u hu hn
    have hu' : u.re ≤ 1 :=
      not_lt.mp fun h ↦ hn.not_ge (hs.analytic u h).meromorphicOrderAt_nonneg
    refine pole_of_S hu' ?_ hn
    have e : S * eta =ᶠ[𝓝[≠] u] f - S * correction m := by
      filter_upwards [Agrees.unique hU hu2 hs hsum hmeta hm u hu, S_ne u] with v hv hv'
      rw [Pi.mul_apply, hv, he v hv', Pi.sub_apply, Pi.mul_apply]
      unfold R
      rw [mul_sub, mul_div_cancel₀ _ hv']
    rw [← meromorphicOrderAt_mul (analytic_S u).meromorphicAt (hmeta u hu),
      meromorphicOrderAt_congr e]
    exact ((hf u).sub ((analytic_S u).mul (hc u hu))).meromorphicOrderAt_nonneg

theorem eta :
    D.EtaLaw m im (m (1/2)) {u | -1 < u.re} ∧ EtaBounds m im {u | -1 < u.re} :=
  sp.eta_of hD (convex_halfSpace_re_gt _).isPreconnected (by norm_num)
    (fun _ hu ↦ sp.analytic_correction hu)

theorem eta_critical (h : ∀ z, m z ≠ 0 → z.re = 1/2) :
    D.EtaLaw m im (m (1/2)) univ ∧ EtaBounds m im univ :=
  sp.eta_of hD isPreconnected_univ trivial
    (by rw [correction_eq_zero h]; exact fun _ _ ↦ analyticAt_const)

end HasPositiveSpectrum

theorem HasSpectrum.eta_bounds
    {K : Type} [Field K] [NumberField K] {D : EulerData K} {n b : ℝ → ℕ}
    (sp : D.HasSpectrum n b) (hD : D.Tempered) :
    EtaBounds n id univ := by
  obtain ⟨⟨η, _, h, -⟩, hb⟩ := sp.toStrip.positive.eta_critical hD (middle_support n)
  intro eta hs
  refine hb eta (fun u hu ↦ ?_)
  have h' : HasSum (fun t ↦ term n id t u) (η u) := by
    simpa [term] using hasSum_middle
      (f := fun k z ↦ (k:ℂ) * Real.sign z.im *
        (((|z.im| : ℝ) : ℂ) / (2 * π)) ^ (-u))
      (by simp) (h u hu)
  rw [(hs u hu).unique h']
  exact h u hu

theorem stripDeterminantEta : StripDeterminantEtaTheorem :=
  fun hD sp ↦ ⟨sp.positive.determinant hD, (sp.positive.eta hD).1,
    fun h ↦ (sp.positive.eta_critical hD h).1⟩

theorem determinantEta : DeterminantEtaTheorem :=
  stripDeterminantEta.critical

end OAI.NumberTheory.Langlands.EulerData
