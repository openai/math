module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Primary
import OAI.NumberTheory.Langlands.CutGauge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Soft

/-!
# Positive sprout and sharp softness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open _root_.Filter
open scoped Topology ENNReal

namespace Space.Gauge

variable {S : Space} {h : S.Gauge} {V X W : Cut S} {a b : ℝ}

/-- A part with all marginal costs from below at most b. -/
def Sprout (h : S.Gauge) (b : ℝ) (W : Cut S) : Prop :=
  ∀ y ≤ W, h.cut W ≤ h.penalty 0 b W y

private lemma plus (h : S.Gauge) {X Y : Cut S} (l : W ≤ X) (g : Y ≤ W)
    (a) (hb : 0 ≤ b) :
    h.penalty a b X Y =
      h.penalty 0 b W Y + ENNReal.ofReal (b * X.gap W) := by
  rw [penalty_def,drift,Cut.gap_of_le (g.trans l),mul_zero,zero_add,
    penalty_def,drift,zero_mul,zero_add,add_assoc,
    ← ENNReal.ofReal_add (mul_nonneg hb (Cut.gap_nonneg ..))
      (mul_nonneg hb (Cut.gap_nonneg ..)),
    ← mul_add,Cut.gap_of_ge g,Cut.gap_of_ge l,Cut.gap_of_ge (g.trans l),
    add_comm (W.rk - _),sub_add_sub_cancel]

lemma sprout (p : 0 < X.rk) (hb : 0 ≤ b) (k : h.cut X ≤ ENNReal.ofReal (b * X.rk)) :
    ∃ W ≤ X, 0 < W.rk ∧ h.Sprout b W := by
  obtain ⟨w,min,-⟩ := ((h.penalty_objective (a := 0) le_rfl hb X).icc
    (show ⊥ ≤ X from bot_le)).exists_least
  have better (y) (hy : y ≤ X) : h.penalty 0 b X w ≤ h.penalty 0 b X y := by
    rw [min]
    exact iInf_le _ (⟨y,bot_le,hy⟩ : RankIcc (show ⊥ ≤ X from bot_le))
  rcases le_or_gt w.val.rk 0 with h0|h0
  · refine ⟨X,le_rfl,p,fun y hy => k.trans (le_trans ?_ (better y hy))⟩
    have eq : w.val = ⊥ := by rwa [← le_bot_iff, ← Cut.gap_nonpos,Cut.gap_bot]
    rw [eq,penalty_def,drift,zero_mul,zero_add,Cut.gap_bot]
    exact le_add_self
  · refine ⟨w,w.upper,h0,fun y hy => ?_⟩
    have e := better y (hy.trans w.upper)
    rw [plus _ w.upper le_rfl _ hb,plus _ w.upper hy _ hb,penalty_self] at e
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp e

/-- Every soft optimum at higher price covers the sprout it targets. -/
lemma Sprout.le (s : h.Sprout b W) (hb : 0 ≤ b) {c : ℝ} (hc : b < c)
    {U} (o : h.Opt a c X U) (l : W ≤ X) : W ≤ U := by
  let j := W ⊓ U
  have k := h.penalty_submod o.na (hb.trans hc.le) X X W U
  rw [sup_idem,inf_idem] at k
  have g : h.penalty a c X j ≤ h.penalty a c X W := by
    apply (ENNReal.add_le_add_iff_right
      (show h.penalty a c X U ≠ ∞ by rw [o.eq]; exact ENNReal.ofReal_ne_top)).mp
    rw [add_comm]
    exact (add_le_add (o.better _) le_rfl).trans k
  rw [plus _ l inf_le_left _ (hb.trans hc.le), plus _ l le_rfl _ (hb.trans hc.le),
    ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top, penalty_self] at g
  have f := s _ bot_le
  rw [penalty_def,h.cut_bot,zero_add] at f
  have n : h.cut j ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((h.cut_le_penalty.trans g).trans f)
  have e := g.trans (s j inf_le_left)
  rw [penalty_def,penalty_def,ENNReal.add_le_add_iff_left n,drift,drift,zero_mul,
    zero_add,zero_add,ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb (Cut.gap_nonneg ..))] at e
  exact (Cut.gap_nonpos.mp (not_lt.mp fun p => (mul_lt_mul_of_pos_right hc p).not_ge e)).trans
    inf_le_right

lemma cheap_of_soft (hb : 0 ≤ b)
    (cover : ∀ a : ℝ, 0 ≤ a → ∃ y, h.Opt a b X y ∧ X ≤ y) :
    h.cut X ≤ ENNReal.ofReal (b * X.rk) := by
  let L := b * X.rk
  have l : 0 ≤ L := mul_nonneg hb (by simpa using Cut.gap_nonneg X ⊥)
  suffices X ∈ closure (h.cut ⁻¹' Set.Iic (ENNReal.ofReal L)) by
    rw [(h.lsc_cut.isClosed_preimage _).closure_eq] at this
    exact this
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y,o,g⟩ := cover ((L+1)/ε) (by positivity)
  have m := o.better ⊥
  rw [penalty_def,penalty_def,drift,Cut.gap_of_le g,mul_zero,add_zero,drift,
    h.cut_bot,Cut.bot_gap,Cut.gap_bot,mul_zero,zero_add,zero_add] at m
  refine ⟨y,le_self_add.trans m,?_⟩
  have r := (ENNReal.ofReal_le_ofReal_iff l).mp (le_add_self.trans m)
  rw [Cut.dist_eq_gap,Cut.gap_of_le g,zero_add]
  by_contra! k
  have z := (mul_le_mul_of_nonneg_left k (show 0 ≤ (L+1)/ε by positivity)).trans r
  rw [div_mul_cancel₀ _ hε.ne'] at z
  linarith

end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
