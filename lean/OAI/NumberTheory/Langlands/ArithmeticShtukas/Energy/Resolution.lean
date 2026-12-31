module

public import Mathlib.Topology.Instances.Real.Lemmas

/-! Choosing a JP resolution α given a signal strength per depth fraction. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy

open Filter Topology

def Resolution (lo hi s M α : ℝ) : Prop :=
  0 < α ∧ α < 1 ∧ 0 < s ∧ lo < hi ∧
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 32 ∧
    M * (8 * α + 24 * ε^2) < ε * ((hi - lo) * s)

theorem resolution_small {lo hi s : ℝ} (lt : lo < hi) (hs : 0 < s) (M : ℝ) :
    ∀ᶠ α in 𝓝[>] 0, Resolution lo hi s M α := by
  have t : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ ε < 1 / 32 ∧ M * (24 * ε) < (hi - lo) * s :=
    (eventually_mem_nhdsWithin).and
      ((t.eventually (gt_mem_nhds (by norm_num))).and
        (((t.const_mul 24).const_mul M).eventually
          (gt_mem_nhds (by rw [mul_zero, mul_zero]; positivity))))
  obtain ⟨ε, pos, small, gap⟩ := h.exists
  filter_upwards [self_mem_nhdsWithin, t.eventually (gt_mem_nhds zero_lt_one),
    ((((t.const_mul 8).add_const (24 * ε^2)).const_mul M)).eventually
      (gt_mem_nhds (a := ε * ((hi - lo) * s)) (by nlinarith))]
    with α hp ho g
  exact ⟨hp, ho, hs, lt, ε, pos, small.le, g⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy
