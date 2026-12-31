module

public import OAI.NumberTheory.Langlands.Degree.HN
public import OAI.NumberTheory.Langlands.Degree.CapacityPenalty

/-!
# Marginal rank and additional charges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree



open Filter Topology
open scoped NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  (D : Degree L)

theorem marginal_right (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[>] t, D.profit u ≤ D.profit t - (u-t) * (rk (D.hn.gt t) - ε) := by
  let := Ranked.metricSpace L
  filter_upwards [((continuous_rk.tendsto _).comp (D.hn.tendsto_gt_right t)).eventually
    (lt_mem_nhds (sub_lt_self _ hε)), self_mem_nhdsWithin] with u hu (htu : t < u)
  rw [le_sub_iff_add_le]
  exact le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hu.le (sub_nonneg.mpr htu.le))) ((D.opt_hn_gt u).secant t)

theorem profit_le_penalize_of_opt {D : Degree L} {t : ℝ} {x : L} (h : D.IsOpt t x)
    (c : ℝ≥0) : D.profit t ≤ (D.penalize x c).profit t := by
  rw [← EReal.coe_le_coe_iff, ← h]
  have h' := (D.penalize x c).net_le_profit t x
  simpa only [net, D.penalize_apply_of_le le_rfl] using h'

theorem profit_penalize_bot (t : ℝ) (c : ℝ≥0) :
    (D.penalize ⊥ c).profit t = D.profit (t + c) := by
  rw [← EReal.coe_eq_coe_iff, coe_profit, coe_profit]
  refine iSup_congr fun x => ?_
  simp only [net, penalize_apply, gap, inf_bot_eq, rk_bot, sub_eq_add_neg,
    ← EReal.coe_neg, add_assoc, ← EReal.coe_add]
  congr 2
  ring

end OAI.NumberTheory.Langlands.Degree
