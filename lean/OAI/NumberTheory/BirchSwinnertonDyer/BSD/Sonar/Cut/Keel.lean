module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Liner.Album
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Shift
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Anchor using continuation
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open BSDSpec.Abelian
open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

open Real

variable {X : Points K} {m : ℂ → ℝ} {d : ℝ}

/-- Identify the limit constant for an Euler logarithm once the
leading term of L is known. -/
lemma keel (good : X.IsAV) (h : Chord (time q) (ear q (tones X.euler)) m d)
    {r : ℕ} {v : ℝ} (lead : X.euler.HasLeading r v) (center : m 0 = r) :
    Crossing h (-log v) := by
  obtain ⟨C,p⟩ := h.crossing
  obtain ⟨f,a,e,e0⟩ := shift_leading.mp lead
  let F := Liner.track X.euler
  have eq : Set.EqOn (fun z => Complex.exp (-dive F z)) (fun z => z^r * f z)
      {z | 0 < z.re} := by
    refine p.an.neg.cexp.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => (analyticAt_id.fun_pow _).mul (a z (.inl hz)).1)
      (convex_halfSpace_gt Complex.reCLM.isLinear _).isPreconnected
      (z₀ := 1) (by simp) ?_
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (by norm_num : 1/2 < (1 : ℂ).re))] with z hz
    obtain ⟨u,s,l⟩ := Liner.record good z hz
    rw [Pi.neg_apply, (p.sum z (by linarith) s.summable).unique s, l]
    simpa using e z hz
  have t : Tendsto (fun x : ℝ => f x) (𝓝[>] 0) (𝓝 (v:ℂ)) := by
    rw [← e0]
    apply (a 0 (.inr rfl)).1.continuousAt.tendsto.comp
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have vC : v = exp (-C) := by
    refine Complex.ofReal_injective
      (tendsto_nhds_unique t ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuous_exp.tendsto _).comp p.limit.neg)).congr' ?_))
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    change ((exp (-(drop F x + m 0 * log x)) : ℝ) : ℂ) = _
    rw [center, neg_add', exp_sub, exp_nat_mul, exp_log hx, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_neg, ← dive_real,
      div_eq_iff (pow_ne_zero _ hn), mul_comm]
    exact eq hx
  rwa [vC, log_exp, neg_neg]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
