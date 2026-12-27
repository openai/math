module

public import Mathlib.Analysis.Analytic.Order

/-!
# Derivatives at a zero with a known factorization
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Analytic

open Filter
open scoped Topology

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {f g : 𝕜 → E} {x : 𝕜} {n : ℕ}

/-- If `f(z) = (z − x)^n • g(z)` near `x`, its `n`-th derivative at `x`
is `n! • g(x)`. This expression works even in positive characteristic. -/
theorem iteratedDeriv_eq_factorial_smul (hg : AnalyticAt 𝕜 g x)
    (h : f =ᶠ[𝓝 x] fun z ↦ (z - x) ^ n • g z) :
    iteratedDeriv n f x = (n.factorial : 𝕜) • g x := by
  induction n generalizing f g with
  | zero => simpa using h.eq_of_nhds
  | succ n ih =>
    have ha : AnalyticAt 𝕜 (fun z ↦ (z - x) • deriv g z + (n.succ : 𝕜) • g z) x :=
      ((analyticAt_id.sub analyticAt_const).smul hg.deriv).add (analyticAt_const.smul hg)
    have he : deriv f =ᶠ[𝓝 x] fun z ↦
        (z - x) ^ n • ((z - x) • deriv g z + (n.succ : 𝕜) • g z) := by
      filter_upwards [hg.eventually_analyticAt, h.eventually_nhds] with z hz he
      have hd := (((hasDerivAt_id z).sub_const x).pow n.succ).smul hz.differentiableAt.hasDerivAt
      rw [(hd.congr_of_eventuallyEq he).deriv]
      simp only [Pi.pow_apply, id_eq, pow_succ, Nat.succ_sub_one, mul_one, smul_add, smul_smul,
        mul_comm (n.succ : 𝕜)]
    rw [iteratedDeriv_succ', ih ha he, sub_self, zero_smul, zero_add, smul_smul,
      Nat.factorial_succ, Nat.cast_mul, mul_comm]

end OAI.Analysis.Analytic
