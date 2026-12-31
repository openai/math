module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import Mathlib.MeasureTheory.Integral.Prod

/-! # Proof of the deviation API -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Probability.Langlands

open _root_.MeasureTheory Bundle

variable {R : Arith}

section

variable [Coherent R] (A : R.Bundle) (x : ℝ)

private theorem slopeL1 : Integrable id A.slope := A.degree.hn_l1

private theorem slopeRank : A.slope.real Set.univ = A.rank :=
  A.hn.law_real_univ.trans (Sb.rk_top _)

private theorem slopeDeg : (∫ t, t ∂A.slope) = A.deg := by
  refine A.degree.mean_hn.trans ?_
  simp [Degree.total]

private theorem pos : A.dPlus x = ∫ t, max (t-x) 0 ∂A.slope :=
  (A.dPlus_eq_profit x).trans (A.degree.profit_eq_callPayoff x)

private theorem neg : A.dNeg x = ∫ t, max (x-t) 0 ∂A.slope := by
  have h := callPayoff_sub_reflect (slopeL1 A) x
  rw [callPayoff_map measurable_neg.aemeasurable, slopeDeg, slopeRank,
    callPayoff, ← pos] at h
  simp_rw [neg_sub_neg] at h
  rw [dNeg]
  linarith

private theorem absolute : A.dAbs x = ∫ t, |t-x| ∂A.slope := by
  have h : Integrable (fun x => x) A.slope := slopeL1 A
  rw [dAbs, pos, neg, ← integral_add]
  · congr 1; funext t
    rcases le_total t x with h | h <;> simp [abs_eq_max_neg, max_def] <;> split_ifs <;> linarith
  · exact (h.sub (integrable_const _)).sup (integrable_const _)
  · exact ((integrable_const _).sub h).sup (integrable_const _)

end

section

variable [Compatible R] (A B : R.Bundle) (x y : ℝ)

private theorem posLe :
    (A.tensor B).dPlus (x+y) ≤ B.rank * A.dPlus x + A.rank * B.dPlus y := by
  rw [pos, Compatible.convolution, Measure.conv,
    integral_map (f := fun t => max (t - (x+y)) 0) measurable_add.aemeasurable
      (((measurable_id'.sub measurable_const).max measurable_const).aestronglyMeasurable)]
  let μ := A.slope.prod B.slope
  have ha : Integrable (fun z => z.1) μ := (slopeL1 A).comp_fst _
  have hb : Integrable (fun z => z.2) μ := (slopeL1 B).comp_snd _
  have pa : Integrable (fun z => max (z.1 - x) 0) μ :=
    (ha.sub (integrable_const _)).sup (integrable_const _)
  have pb : Integrable (fun z => max (z.2 - y) 0) μ :=
    (hb.sub (integrable_const _)).sup (integrable_const _)
  refine le_trans ?_ (show (∫ z, max (z.1 - x) 0 + max (z.2 - y) 0 ∂μ) = _ from ?_).le
  · apply integral_mono (((ha.add hb).sub (integrable_const _)).sup (integrable_const _))
      (pa.add pb)
    intro z
    show max (z.1 + z.2 - (x+y)) 0 ≤ max (z.1 - x) 0 + max (z.2 - y) 0
    exact max_le (by rw [add_sub_add_comm]; gcongr <;> exact le_max_left ..) (by positivity)
  · rw [integral_add pa pb, ← slopeRank, ← slopeRank, pos, pos]
    exact congrArg₂ _ (integral_fun_fst (fun t => max (t-x) 0))
      (integral_fun_snd (fun t => max (t-y) 0))

private theorem negLe :
    (A.tensor B).dNeg (x+y) ≤ B.rank * A.dNeg x + A.rank * B.dNeg y := by
  have d : (A.tensor B).deg = A.rank * B.deg + A.deg * B.rank := by
    have r (A : R.Bundle) : R.rk A.obj = A.rank := R.rank_iso A.iso
    rw [← r, ← r]
    exact R.deg_tensor ..
  have r : (A.tensor B).rank = A.rank * B.rank := R.rank_tensor ..
  rw [dNeg, dNeg, dNeg, d, r]
  linarith [posLe A B x y]

private theorem absoluteLe :
    (A.tensor B).dAbs (x+y) ≤ B.rank * A.dAbs x + A.rank * B.dAbs y := by
  rw [dAbs, dAbs, dAbs]
  linarith [posLe A B x y, negLe A B x y]

end

public theorem DeviationAPI.proof : DeviationAPI where
  dPlus_integral := pos
  dNeg_integral := neg
  dAbs_integral := absolute
  dPlus_tensor_le := posLe
  dNeg_tensor_le := negLe
  dAbs_tensor_le := absoluteLe

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
