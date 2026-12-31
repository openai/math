module

public import OAI.NumberTheory.Langlands.EulerData.Mixed
public import OAI.Analysis.Langlands.LaplacePower

/-!
# One-sided tests `x_+^{u-1}exp(-zx)`

The local trace at `u=2` gives the derivative of the logarithmic derivative.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Analysis.Langlands

open Set Filter Complex MeasureTheory
open scoped Topology Real ComplexConjugate

variable {s u z : ℂ}

namespace Mellin

/-- Mellin test, supported on the nonnegative half. -/
def test (s u : ℂ) : ℝ → ℂ :=
  (Ioi 0).indicator (gammaKernel u (s-1/2))

lemma test_ok (hs : 1 < s.re) (hu : 2 ≤ u.re) :
    Continuous (test s u) ∧ ∃ a C L : ℝ, TestBounds a C L 2 (test s u) := by
  have hb : 1/2 < (s-1/2).re := by simp; linarith
  obtain ⟨L, hL⟩ := lipschitz_gammaKernel (z := s-1/2) hu (by linarith)
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  obtain ⟨C,hC,h⟩ := decay_gammaKernel (s := u) (by linarith) ha'
  refine ⟨hL.continuous, a, C, L, ha, hL.continuous.measurable, (fun x ↦ ?_),
    fun {x y} _ _ ↦ hL.norm_sub_le x y⟩
  by_cases hx : x ∈ Ioi (0:ℝ)
  · rw [test, indicator_of_mem hx, abs_of_pos hx]
    exact h _ hx
  rw [test, indicator_of_notMem hx, norm_zero]
  positivity

lemma test_neg (s u : ℂ) {x : ℝ} (hx : x ≤ 0) : test s u x = 0 :=
  indicator_of_notMem (not_lt_of_ge hx) _

lemma laplace_test (hs : z.re < s.re) (hu : 0 < u.re) :
    laplace (test s u) (z-1/2) = (s-z) ^ (-u) * Gamma u := by
  have e : (fun x : ℝ ↦ exp ((z-1/2)*x) • test s u x) =
      (Ioi 0).indicator (gammaKernel u (s-z)) := by
    ext x : 1
    by_cases hx : x ∈ Ioi (0:ℝ)
    · rw [test, indicator_of_mem hx, indicator_of_mem hx, gammaKernel, gammaKernel, smul_eq_mul,
        mul_left_comm, ← exp_add]
      ring_nf
    simp [test, hx]
  rw [laplace_eq_integral, e, integral_indicator measurableSet_Ioi,
      integral_gammaKernel hu (by simpa using hs)]

lemma arch_test (s u μ : ℂ) :
    archDist μ (test s u) =
      ∫ x in Ioi 0, gammaKernel u (s+μ) x / (1-exp (-2*x)) := by
  rw [archDist, test_neg _ _ le_rfl, mul_zero, zero_add]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ ?_)
  simp only [archIntegrand, test_neg _ _ le_rfl, mul_zero, sub_zero]
  rw [test, indicator_of_mem hx, gammaKernel, gammaKernel, mul_left_comm, ← exp_add]
  ring_nf

variable {K : Type} [Field K] [NumberField K]

lemma primeTerm_test (D : EulerData K) (s u : ℂ) (p : FinPlace K × ℕ+) :
    D.primeTerm (test s u) p = D.logTerm s p * (primeTimeK p : ℂ)^u := by
  rw [D.primeTerm_factor s p (w := (primeTimeK p : ℂ)^(u-1))
      (by rw [test, indicator_of_mem (show primeTimeK p ∈ Ioi 0 from primeTimeK_pos p),
        gammaKernel, mul_comm]), vonMangoldtTerm_eq]
  rw [cpow_sub _ _ (by exact_mod_cast (primeTimeK_pos p).ne'), cpow_one]
  field_simp [show (primeTimeK p : ℂ) ≠ 0 by exact_mod_cast (primeTimeK_pos p).ne']

lemma trace_test (D : EulerData K) (s u : ℂ) :
    D.trace (test s u) = (∑' p, D.primeTerm (test s u) p) +
      (D.shifts.map (fun μ ↦ archDist μ (test s u))).sum := by
  let g (x : ℝ) := conj (test s u (-x))
  have hg (x : ℝ) (hx : 0 ≤ x) : g x = 0 := by
    simp [g, test_neg _ _ (neg_nonpos.mpr hx)]
  have hp (p) : D.primeTerm g p = 0 := by simp [primeTerm, hg _ (primeTimeK_pos p).le]
  have ha (μ : ℂ) : archDist μ g = 0 := (archDist_congr μ (g := fun _ ↦ 0) hg).trans (by simp)
  have hh : D.half g = 0 := by simp [half, hp, hg 0 le_rfl, ha]
  rw [trace, hh, map_zero, add_zero, half, test_neg _ _ le_rfl, mul_zero, sub_zero]

end Mellin

open Mellin

/-- Differentiate convergent resolvent differences. The divided differences near
`s` are dominated by a constant times one such absolute sum. -/
lemma deriv_of_resolvent {ι : Type} {c z : ι → ℂ} {f : ℂ → ℂ}
    (h : ∀ᶠ t in 𝓝 s,
      (∀ i, c i ≠ 0 → t ≠ z i) ∧
      HasSum (fun i ↦ c i * ((t-z i)⁻¹ - (s-z i)⁻¹)) (f t - f s)) :
    ∃ S, HasSum (fun i ↦ c i / (s-z i)^2) S ∧ HasDerivAt f (-S) s := by
  let ker (t : ℂ) (i : ι) := c i / (s-z i) / (t-z i)
  have hs (i : ι) (hi : c i ≠ 0) := sub_ne_zero.mpr (h.self_of_nhds.1 i hi)
  have he : ∀ᶠ t in 𝓝[≠] s, HasSum (ker t) (-slope f s t) := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    rw [slope_def_field]
    refine (ht.2.div_const _).neg.congr_fun (fun i ↦ ?_)
    unfold ker
    by_cases hi : c i = 0
    · simp [hi]
    have : t ≠ s := ht'
    field_simp [hs i hi, sub_ne_zero.mpr (ht.1 i hi), sub_ne_zero.mpr this]
    ring
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp h
  have hn : Metric.ball s (r/2) ∈ 𝓝[≠] s :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨y,hy,hy'⟩ := (he.and hn).exists
  have hbnd := hy.summable.norm.mul_right 3
  have hdom (t : ℂ) (ht : dist t s < r/2) (i : ι) :
      ‖ker t i‖ ≤ ‖ker y i‖ * 3 := by
    by_cases hi : c i = 0
    · simp [ker, hi]
    have hz : r ≤ dist s (z i) := by
      by_contra! e
      exact (hb (by simpa [Metric.mem_ball, dist_comm (z i)] using e)).1 i hi rfl
    have ha (v : ℂ) := abs_le.mp (abs_dist_sub_le v s (z i))
    have hy : dist y s < r/2 := hy'
    simp only [ker, norm_div, ← dist_eq_norm]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith [ha t]) (by linarith [ha y]), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [ha t, ha y]) (by positivity)
  have hsumm := hbnd.of_norm_bounded (hdom s (by simp; positivity))
  refine ⟨_, hsumm.hasSum.congr_fun (fun i ↦ by rw [sq, div_mul_eq_div_div]), ?_⟩
  have hlim (i : ι) : Tendsto (ker · i) (𝓝[≠] s) (𝓝 (ker s i)) := by
    by_cases hi : c i = 0
    · simp [ker, hi]
    exact tendsto_const_nhds.div (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.sub_const _)) (hs i hi)
  rw [hasDerivAt_iff_tendsto_slope]
  apply (tendsto_tsum_of_dominated_convergence hbnd hlim (Eventually.mono hn hdom)).neg.congr'
  filter_upwards [he] with t ht
  rw [ht.tsum_eq, neg_neg]

private lemma gamma_two : Gamma 2 = 1 := by
  convert! Gamma_nat_eq_factorial 1 using 2 <;> norm_num

lemma laplace_two (hs : z.re < s.re) :
    laplace (test s 2) (z-1/2) = 1 / (s-z)^2 := by
  rw [laplace_test hs (by norm_num), gamma_two, cpow_neg]
  norm_num

private lemma deriv_gamma {μ : ℂ} (h : 0 < (s+μ).re) :
    HasDerivAt (fun w ↦ digammaℝ (w + μ)) (archDist μ (test s 2)) s := by
  let z := s + μ
  obtain ⟨S,hs,hd⟩ := deriv_of_resolvent (s := z) (z := fun n : ℕ ↦ -(2*n))
    (c := fun _ ↦ 1) (f := fun t ↦ -digammaℝ t) (by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h] with t ht
      change 0 < t.re at ht
      refine ⟨fun n _ e ↦ ?_, ?_⟩
      · rw [e] at ht
        simp at ht
        linarith
      · simpa [z, sub_eq_add_neg, add_comm] using hasSum_digammaℝ_sub h ht)
  have hd' : HasDerivAt digammaℝ S z := by
    change HasDerivAt (-digammaℝ) (-S) z at hd
    simpa using hd.neg
  have hs' := hasSum_gammaBose (s := 2) (by norm_num) h
  rw [arch_test, (hs'.unique (hs.congr_fun (fun n ↦ by
    rw [gamma_two, cpow_neg]
    norm_num [z])))]
  simpa [Function.comp_def] using hd'.comp s ((hasDerivAt_id s).add_const μ)

private lemma deriv_arch (M : Multiset ℂ) (h : ∀ μ ∈ M, 0 < (s+μ).re) :
    HasDerivAt (fun t ↦ (M.map (fun μ ↦ digammaℝ (t+μ))).sum)
      (M.map (fun μ ↦ archDist μ (test s 2))).sum s := by
  induction M using Multiset.induction with
  | empty => exact hasDerivAt_const ..
  | @cons μ M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (deriv_gamma (h μ (by simp))).add (ih (fun y hy ↦ h y (by simp [hy])))

variable {K : Type} [Field K] [NumberField K] {D : EulerData K}

private lemma deriv_prime (hD : D.Tempered) (hs : 0 + 1 < s.re) :
    HasDerivAt (fun z ↦ ∑' p, D.vonMangoldtTerm z p) (-(∑' p, D.primeTerm (test s 2) p)) s := by
  obtain ⟨b,hb,hbs⟩ := exists_between hs
  have hc : Convex ℝ {z : ℂ | b < z.re} := convex_halfSpace_gt reLm.isLinear b
  rw [← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected (hD.growth.summable_rpow_norm_logTerm (s := b) hb 2)
    (g' := fun p z ↦ -D.primeTerm (test z 2) p)
    (isOpen_lt continuous_const continuous_re) hc.isPreconnected ?_ ?_ hbs
    (hD.growth.summable_vonMangoldtTerm hs) hbs
  · intro p z _
    simp_rw [primeTerm_test, vonMangoldtTerm_eq]
    convert! (D.hasDerivAt_logTerm z p).const_mul (primeTimeK p : ℂ) using 1
    norm_num [vonMangoldtTerm_eq]
    ring
  · intro p z hz
    rw [norm_neg, primeTerm_test, norm_mul, norm_cpow_eq_rpow_re_of_pos (primeTimeK_pos _),
      re_ofNat, mul_comm]
    exact mul_le_mul_of_nonneg_left (D.norm_logTerm_antitone _ (le_of_lt hz))
      (Real.rpow_nonneg (primeTimeK_pos _).le _)

/-- The local side for the one-sided test `x_+ exp(-(s-1/2)x)`. -/
lemma Tempered.second (hD : D.Tempered) (hs : 1 < s.re) :
    HasDerivAt (logDeriv D.raw) (D.trace (test s 2)) s := by
  have hd := deriv_arch D.shifts (s := s) (fun μ hμ ↦ by
    rw [add_re]
    linarith [hD.shifts_nonneg μ hμ])
  rw [trace_test, add_comm, ← sub_neg_eq_add]
  refine ((hd.const_add (Real.log D.conductor / 2 : ℂ)).sub (deriv_prime hD (by linarith)))
    |>.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with t ht
  exact hD.logDeriv_raw ht

end OAI.NumberTheory.Langlands.EulerData
