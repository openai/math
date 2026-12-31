module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bid
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# Penalty and height limits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Space.Gauge

open _root_.Filter
open scoped ENNReal Topology

variable {S : Space} (h : S.Gauge)
variable {a b d : ℝ} {X Y W B : Cut S}

variable (hd : 0 ≤ d)
include hd

theorem bill_of_le (b) (e : X ≤ W) :
    h.bill d W = h.penalty d b X W + ENNReal.ofReal (d * X.rk) := by
  rw [bill, penalty, Cut.gap_of_le e, mul_zero, add_zero, add_assoc,
    ← ENNReal.ofReal_add (mul_nonneg hd (W.gap_nonneg X)) (mul_nonneg hd X.rk_nonneg),
    ← mul_add, Cut.gap_of_ge e, sub_add_cancel]

theorem bid_sub (b) (X : Cut S) :
    ENNReal.ofReal (h.bid d X - d * X.rk) = ⨅ W, ⨅ (_ : X ≤ W), h.penalty d b X W := by
  rw [← ENNReal.add_left_inj (ENNReal.ofReal_ne_top (r := d * X.rk)),
    ← ENNReal.ofReal_add (sub_nonneg.mpr (h.rank_le_bid hd X)) (mul_nonneg hd X.rk_nonneg),
    sub_add_cancel, ofReal_bid, ENNReal.iInf_add]
  refine iInf_congr fun W => ?_
  rw [ENNReal.iInf_add]
  exact iInf_congr fun e => h.bill_of_le hd b e

theorem soft_le_bid (b) (X : Cut S) : h.soft d b X ≤ h.bid d X - d * X.rk := by
  rw [← ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (h.rank_le_bid hd X)), h.bid_sub hd b]
  exact le_iInf₂ fun _ _ => h.soft_le_penalty ..

theorem bid_sub_le (X : Cut S) :
    ENNReal.ofReal (h.bid d X - d * X.rk) ≤ h.cut X := by
  rw [h.bid_sub hd d]
  exact (iInf₂_le X le_rfl).trans (h.penalty_self ..).le

theorem tendsto_soft_bid (X : Cut S) :
    Tendsto (fun b => h.soft d b X) atTop (𝓝 (h.bid d X - d * X.rk)) := by
  suffices p : Tendsto (fun b => ENNReal.ofReal (h.soft d b X)) atTop
      (𝓝 (ENNReal.ofReal (h.bid d X - d * X.rk))) by
    simpa [Function.comp_def, ENNReal.toReal_ofReal h.soft_nonneg,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (h.rank_le_bid hd X))] using
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp p
  rw [h.bid_sub hd 0]
  have bound := Cut.le_axis.mpr X.in_keys
  have e := MinObjective.tendsto_penalty_trunc _
    (h.penalty_objective hd le_rfl X) (drift_objective le_rfl zero_le_one X)
    (h.penalty_inf hd le_rfl (h.flat_axis _) bound)
    (fun W => ENNReal.ofReal_le_ofReal (drift_inf le_rfl zero_le_one bound W))
  simp only [drift, zero_mul, one_mul, zero_add, ENNReal.ofReal_eq_zero, Cut.gap_nonpos] at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [ofReal_soft]
  refine iInf_congr fun W => ?_
  rw [penalty, zero_mul, add_zero, add_assoc, ← ENNReal.ofReal_mul ht,
    ← ENNReal.ofReal_add (mul_nonneg hd (W.gap_nonneg X)) (mul_nonneg ht (X.gap_nonneg W)),
    penalty]

omit hd

theorem tendsto_soft (X : Cut S) :
    Tendsto (fun d => ENNReal.ofReal (h.soft d d X)) atTop (𝓝 (h.cut X)) := by
  have bound := Cut.le_axis.mpr X.in_keys
  have e := MinObjective.tendsto_penalty_trunc _
    h.cut_objective (drift_objective zero_le_one zero_le_one X)
    (fun W => by rw [inf_comm]; exact (h.flat_axis _).inf_le W)
    (fun W => ENNReal.ofReal_le_ofReal (drift_inf zero_le_one zero_le_one bound W))
  simp only [drift, one_mul, ← Cut.dist_eq_gap, ENNReal.ofReal_eq_zero, dist_le_zero] at e
  simp only [iInf_iInf_eq_left] at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [ofReal_soft]
  refine iInf_congr fun W => ?_
  rw [penalty, Cut.dist_eq_gap, ← ENNReal.ofReal_mul ht, mul_add]

theorem tendsto_bid_sub (X : Cut S) :
    Tendsto (fun d => ENNReal.ofReal (h.bid d X - d * X.rk)) atTop (𝓝 (h.cut X)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.tendsto_soft X) tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with d hd using
      ENNReal.ofReal_le_ofReal (h.soft_le_bid hd d X)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with d hd using h.bid_sub_le hd X

end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
