module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.NumberTheory.Langlands.Port.PortGrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.GrowLink
import OAI.Probability.Langlands.CallConvolution
import Mathlib.Analysis.Convex.Integral

/-!
# Replica bound

In a chamber, compare a predicate and its copy on a second wire factor.
In terms of displacements, this compares two independent replicas;
with one collapsed to its mean, gap can only decrease by Jensen.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open Probability.Langlands
open _root_.MeasureTheory
open scoped Ac

variable {R : Arith} {v : R.Place} (e : v.Eval) (A : R.Bundle)

private theorem replica_disp [EvalSimplex] (hr : 0 < A.rank) (x : v.Lat A) :
    callPayoff (e.disp 0 x) (e.value x / A.rank) * A.rank ≤
      callPayoff (e.disp ((0 : v.Lat A).tensor x) (x.tensor (0 : v.Lat A))) 0 := by
  have : NeZero (e.disp x 0) := ⟨fun h => hr.ne' (by rw [← e.disp_univ x 0, h]; simp)⟩
  have j := (convexOn_callPayoff (e.integrable_disp 0 x)).map_average_le
    (continuous_callPayoff (e.integrable_disp 0 x)).continuousOn
    isClosed_univ (.of_forall fun _ => Set.mem_univ _)
    ((integrable_const (0 : ℝ)).sub (e.integrable_disp x 0))
    (integrable_callPayoff_sub (e.integrable_disp 0 x) (e.integrable_disp x 0) 0)
  rw [average_eq, average_eq, e.disp_univ] at j
  simp only [Pi.sub_apply, id_eq, zero_sub, integral_neg (fun t : ℝ => t), integral_disp,
    value_zero, neg_neg, smul_eq_mul, inv_mul_eq_div] at j
  rw [disp_tensor, callPayoff_conv (e.integrable_disp ..) (e.integrable_disp ..),
    ← le_div_iff₀ hr]
  simpa only [zero_sub] using j

variable [RankQuotients.{0}]

private theorem gap_grow {d : ℝ} (x y : (v.redPP (-d) 0).pred A.inB) :
    Langlands.gap (e.Q (-d) 0 x) (e.Q (-d) 0 y) =
      e.value (v.grow (-d) 0 A x) -
        e.value (v.grow (-d) 0 A x ⊓ v.grow (-d) 0 A y) := by
  rw [← grow_inf, value_grow, value_grow, add_sub_add_left_eq_sub]
  exact (e.Q _ _).gap_app x y

omit [RankQuotients.{0}] in
private theorem marker {d t : ℝ} (ht : 0 ≤ t) (hd : t ≤ d) :
    v.grow (-d) 0 A (v.redMark (-d) 0 t A.inB) = BT.shift 0 (-t) := by
  change v.grow _ _ A (v.slide (-d) (0 - max t 0) (-d) 0 A.obj).range = _
  rw [max_eq_left ht, zero_sub, ← Mor.push_top, grow_prefix_slide _ (neg_le_neg hd)
    (neg_nonpos.mpr ht), grow_top, Lat.scalarLat_eq]

private theorem tensor_gap {d : ℝ} (p : (v.redPP (-d) 0).pred A.inB) :
    Langlands.gap ((e.chamberTensor (-d) 0).cyl A.inB (e.Q _ _ p))
      ((e.chamberTensor (-d) 0).lcyl A.inB (e.Q _ _ p)) =
    callPayoff (e.disp ((0 : v.Lat A).tensor (v.grow _ _ A p))
      ((v.grow _ _ A p).tensor (0 : v.Lat A))) 0 := by
  rw [call_disp, BT.shift_zero, inf_comm,
    ← Port.lat_inl, ← Port.lat_inr]
  erw [Port.lat_grow (B := A.tensor A), Port.lat_grow (B := A.tensor A),
    ← gap_grow, TensorPP.port_inl, TensorPP.port_inr,
    e.Q_cyl, (e.chamberTensor_compat _ _).lcyl]

public theorem replica_gap [EvalSimplex] (hr : 0 < A.rank)
    {d : ℝ} (hd : 0 ≤ d) (x : (e.chamber (-d) 0).pred A.inB)
    (hx : rk x ≤ d * A.rank) :
    Langlands.gap x (e.mark (-d) 0 (d - rk x / A.rank) A.inB) * A.rank ≤
    Langlands.gap ((e.chamberTensor (-d) 0).cyl A.inB x) ((e.chamberTensor (-d) 0).lcyl A.inB x) := by
  let t := d - rk x / A.rank
  have ht : 0 ≤ t := sub_nonneg.mpr ((div_le_iff₀ hr).mpr hx)
  have htd : t ≤ d := sub_le_self _ (div_nonneg ((e.chamber _ _).rk_nonneg x) hr.le)
  obtain ⟨p,hp⟩ := (e.Q (-d) 0).surj x
  have ev : e.value (v.grow (-d) 0 A p) / A.rank = -t := by
    have k : e.len (show Sb _ from p).obj = rk x := by
      rw [← hp]
      exact ((e.Q _ _).len_app _).symm
    rw [value_grow, k, add_div, mul_div_cancel_left₀ _ hr.ne', min_eq_left
      (neg_nonpos.mpr hd), neg_add_eq_sub]
    exact (neg_sub ..).symm
  change Langlands.gap x (e.mark _ _ t _) * _ ≤ _
  rw [← hp, tensor_gap, ← Q_redMark, gap_grow, marker _ ht htd, ← ev, inf_comm,
    ← call_disp]
  exact replica_disp _ _ hr _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
