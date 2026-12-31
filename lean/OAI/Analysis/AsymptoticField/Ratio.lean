module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval

namespace OAI.Analysis

open Set

/-- Multiplicative chain along an unordered interval, for weights
`W` on a line. -/
public theorem AsymptoticField.ratio_chain
    {T : Type*} [LinearOrder T] {r s t : T}
    (W : T → ℝ) (hr : r ∈ uIcc s t) (hne : W r ≠ 0) :
    W (max r t) / W (min r t) * (W (max s r) / W (min s r))
      = W (max s t) / W (min s t) := by
  rcases mem_uIcc.mp hr with ⟨a, b⟩ | ⟨a, b⟩
  · rw [max_eq_right b, min_eq_left b, max_eq_right a, min_eq_left a,
      max_eq_right (a.trans b), min_eq_left (a.trans b)]
    exact div_mul_div_cancel₀ hne
  · rw [max_eq_left a, min_eq_right a, max_eq_left b, min_eq_right b,
      max_eq_left (a.trans b), min_eq_right (a.trans b), mul_comm]
    exact div_mul_div_cancel₀ hne

end OAI.Analysis
