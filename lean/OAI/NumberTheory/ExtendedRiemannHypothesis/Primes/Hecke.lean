module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Dirichlet
public import OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums
-- We also need the internal explicit difference with log derivative.
import all OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums
import all OAI.NumberTheory.Transcendence.Arith.Prime.PrimeIdeal
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory

/-!
# The degree-one prime series for Hecke characters

`hecke_hasResidues`, `hecke_residue`: the prime series with weight at
`p` given by the sum of Euler coefficients at primes of norm `p` times
`(p-1)/p² * log p` (exponent `1-s` on `p`, as in `HasResidues`) has
a simple-pole meromorphic continuation in `Re s > 1 / 2`. Its residues are
minus the orders of the Hecke L-function; in `Re s ≥ 1` these vanish
except for the trivial character at 1.

See `OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums` for the boundary analysis. We need
to reach inside the critical strip: on any closed half-plane of real
part `≥ 1 / 2 + 2ε` the correction for excluding higher degrees and
higher powers is dominated by a sum of `p⁻¹⁻²ᵋ`. The adjustment in
our prime series by `1 - 1/p` is another convergent correction.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter OAI.NumberTheory.Transcendence Arith PeriodRelations.Frobenius.CharacterSums
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] (χ : CFT.Hecke K)

-- In Frobenius.CharacterSums notation: `L χ` is the Hecke L-function. At a finite
-- place, `d` is the Euler denominator `1 - x`, and `error` is the
-- correction (to subtract from its log derivative) for higher powers
-- or higher residue degree. These errors are summed over places above
-- each `p` into `term`, then over `p` into `E`. `res` is minus the
-- order of the L-function; `F_sum` supplies the Dirichlet series in
-- the right half-plane after error subtraction.

attribute [local instance] Thesis.assemblyStepLTheory

namespace HeckePrimeAux

section Error

open Arith.Prime.PIT.Analytic (normReal norm_two norm_eq norm_pos card_bound)

-- A uniform lower bound for all the Euler denominators.
private def lower : ℝ := 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))

private lemma lower_pos : 0 < lower :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

private lemma lower_le_d (v : FinPlace K) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    lower ≤ ‖d χ v s‖ := by
  have h := norm_add_le (d χ v s) (x χ v s)
  rw [show d χ v s + x χ v s = 1 by simp [d], norm_one] at h
  exact sub_le_iff_le_add.mpr (h.trans (by
    gcongr
    exact (x_bound χ v hs).trans
      (Real.rpow_le_rpow_of_nonpos (by norm_num) (norm_two v) (by norm_num))))

private lemma bound_error {ε : ℝ} (hε : 0 < ε) (v : FinPlace K) {s : ℂ}
    (hs : 1 / 2 + 2 * ε ≤ s.re) :
    ‖error χ v s‖ ≤ 1 / ε / lower * (v.resPrime.val : ℝ) ^ (-1 - 2 * ε) := by
  let j : ℕ := if v.f = 1 then 2 else 1
  have hl := lower_pos
  have hv := norm_pos v
  have hp : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  rw [error, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_two v]))]
  calc
    _ ≤ normReal v ^ ε / ε * (normReal v ^ (-(1 / 2 + 2 * ε))) ^ j / lower := by
      gcongr
      · exact Real.log_le_rpow_div hv.le hε
      · exact x_bound χ v hs
      · exact lower_le_d χ v (by linarith)
    _ = 1 / ε / lower * normReal v ^ (ε + -(1 / 2 + 2 * ε) * (j : ℝ)) := by
      rw [Real.rpow_add hv, Real.rpow_mul_natCast hv.le]; ring
    _ ≤ _ := by
      rw [norm_eq, ← Real.rpow_natCast_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp.le ?_)
        (by positivity)
      unfold j
      split
      · next h => rw [h]; push_cast; linarith
      · have : 2 ≤ (v.f : ℝ) := by
          exact_mod_cast (show 2 ≤ v.f by have := v.f_pos; omega)
        push_cast
        nlinarith

private lemma analyticAt_E {s : ℂ} (hs : 1 / 2 < s.re) : AnalyticAt ℂ (E χ) s := by
  obtain ⟨ε, hε, hsε⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 / 2 + 2 * ε < s.re :=
    ⟨(s.re - 1 / 2) / 4, by linarith, by linarith⟩
  have hU : IsOpen {z : ℂ | 1 / 2 + 2 * ε < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  let majorant (p : Nat.Primes) := 1 / ε / lower * (p.val : ℝ) ^ (-1 - 2 * ε)
  have hsum : Summable majorant :=
    ((Real.summable_nat_rpow.mpr (by linarith)).subtype Nat.Prime).mul_left _
  refine (Complex.differentiableOn_tsum_of_summable_norm (F := term χ)
    (hsum.mul_left (Module.finrank ℚ K : ℝ)) ?_ hU ?_).analyticAt (hU.mem_nhds hsε)
  · intro p
    refine DifferentiableOn.fun_sum fun v _ =>
      .div (by unfold x; fun_prop) (by unfold d x; fun_prop) ?_
    intro z (hz : 1 / 2 + 2 * ε < z.re)
    exact norm_pos_iff.mp (lower_pos.trans_le (lower_le_d χ v (by linarith)))
  · intro p z (hz : 1 / 2 + 2 * ε < z.re)
    refine (norm_sum_le_of_le _ (n := fun _ => majorant p) (fun v hv => ?_)).trans ?_
    · have he : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
      exact he ▸ bound_error χ hε v hz.le
    rw [Finset.sum_const, nsmul_eq_mul]
    have := lower_pos
    exact mul_le_mul_of_nonneg_right (card_bound K p) (by unfold majorant; positivity)

end Error

section Log

-- `HasResidues` uses the value of the regular part at the center,
-- so we need the constant term of the Laurent expansion at every point.
private def regular (s : ℂ) :=
  limUnder (𝓝[≠] s) (fun z => logDeriv (L χ)⁻¹ z - res χ s / (z - s))

private lemma res_eq_zero {s : ℂ} (hne : L χ s ≠ 0) :
    res χ s = 0 := by
  have hnf : MeromorphicNFAt (L χ) s := χ.L_meromorphicNFAt ∅ s
  simp [res, hnf.meromorphicOrderAt_eq_zero_iff.mpr hne]

private lemma regular_eq {s : ℂ} (hne : L χ s ≠ 0) :
    regular χ s = logDeriv (L χ)⁻¹ s := by
  have hnf : MeromorphicNFAt (L χ) s := χ.L_meromorphicNFAt ∅ s
  have ha : AnalyticAt ℂ (L χ) s := hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    (hnf.meromorphicOrderAt_eq_zero_iff.mpr hne).ge
  have hc : ContinuousAt (logDeriv (L χ)⁻¹) s :=
    ((ha.inv hne).deriv.div (ha.inv hne) (inv_ne_zero hne)).continuousAt
  simpa [regular, res_eq_zero χ hne] using
    (continuousAt_iff_punctured_nhds.mp hc).limUnder_eq

private lemma analytic_regular_sub (s : ℂ) :
    AnalyticAt ℂ (fun z => regular χ z - res χ s / (z - s)) s := by
  have hm : MeromorphicAt (L χ) s := χ.L_meromorphicAt ∅ s
  have hEq : logDeriv (L χ)⁻¹ =ᶠ[𝓝[≠] s] regular χ := by
    have ho : meromorphicOrderAt (L χ) s ≠ ⊤ := by rw [order_eq]; simp
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp ho]
      with z hz using (regular_eq χ hz).symm
  have hm' : MeromorphicAt (regular χ) s :=
    (hm.inv.deriv.div hm.inv).congr hEq
  refine MeromorphicAt.analyticAt (hm'.sub (by fun_prop)) ?_
  obtain ⟨g, hg, he⟩ := pole χ s
  have ht : Tendsto (fun z => logDeriv (L χ)⁻¹ z - res χ s / (z - s))
      (𝓝[≠] s) (𝓝 (g s)) := by
    apply (continuousAt_iff_punctured_nhds.mp hg).congr'
    filter_upwards [he] with z hz
    rw [hz]
    ring
  have hreg : regular χ s = g s := ht.limUnder_eq
  rw [continuousAt_iff_punctured_nhds, sub_self, div_zero, sub_zero, hreg]
  exact ht.congr' (hEq.sub (EventuallyEq.refl ..))

end Log

private def series (s : ℂ) : ℂ := regular χ s - E χ s

private theorem series_sub {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (fun z => series χ z - res χ s / (z - s)) s := by
  simp_rw [series, sub_right_comm _ (E χ _)]
  exact (analytic_regular_sub χ s).sub (analyticAt_E χ hs)

private theorem series_sum {s : ℂ} (hs : 1 < s.re) :
    res χ s = 0 ∧ HasSum (fun p => summand (weight χ) p s) (series χ s) := by
  have h : L χ s ≠ 0 := χ.L_ne_zero ∅ hs
  refine ⟨res_eq_zero χ h, ?_⟩
  rw [series, regular_eq χ h]
  exact F_sum χ hs

private theorem summand_diff (a : Nat.Primes → ℂ) (p : Nat.Primes) (s : ℂ) :
    a p * dLog p * Complex.exp ((1 - s) * Real.log p.val) =
      summand a p s - summand a p (s + 1) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have he : Complex.exp (Real.log p.val) = (p.val : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hp, Complex.ofReal_natCast]
  have hp' : (p.val : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [summand, summand, neg_add_rev, add_mul, neg_one_mul, Complex.exp_add, Complex.exp_neg, he,
    show 1 - s = 1 + -s from sub_eq_add_neg _ _, add_mul, one_mul, Complex.exp_add, he, dLog]
  push_cast
  field_simp

end HeckePrimeAux

open HeckePrimeAux

/-- The Dirichlet series on degree-one primes from Euler coefficients of a Hecke
character (including the `1-1/p` adjustment) has a simple-pole meromorphic
continuation to the half-plane of real part greater than one half, with
residues minus the orders of the corresponding L-function. -/
public theorem hecke_hasResidues :
    HasResidues (fun p => weight χ p * dLog p)
      (fun s => -((meromorphicOrderAt (χ.L ∅) s).untop₀ : ℂ)) := by
  suffices HasResidues (fun p => weight χ p * dLog p) (fun s => (res χ s : ℂ)) by
    simpa only [res, L, Int.cast_neg] using this
  refine ⟨fun s => series χ s - series χ (s + 1), fun s hs => ?_, fun s hs => ?_⟩
  · simp_rw [sub_right_comm _ (series χ (_ + 1))]
    have h : 1 < (s + 1).re := by simp; linarith
    have ha : AnalyticAt ℂ (series χ) (s + 1) := by
      simpa [(series_sum χ h).1] using series_sub χ (lt_trans (by norm_num) h)
    exact (series_sub χ hs).sub (ha.comp (f := fun z => z + 1) (by fun_prop))
  · have h : 1 < (s + 1).re := by simp; linarith
    refine ⟨by simp [(series_sum χ hs).1], ?_⟩
    simp_rw [summand_diff]
    exact (series_sum χ hs).2.sub (series_sum χ h).2

/-- The boundary normalization of the residues in `hecke_hasResidues`. -/
public theorem hecke_residue {s : ℂ} (hs : 1 ≤ s.re) :
    -((meromorphicOrderAt (χ.L ∅) s).untop₀ : ℂ) =
      if s = 1 ∧ χ = 1 then 1 else 0 := by
  rw [← Int.cast_neg]
  change (res χ s : ℂ) = _
  by_cases h : s = 1
  · subst s; simp [res_one]
  · simp [h, res_eq_zero χ (nonvanishing χ hs h)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
