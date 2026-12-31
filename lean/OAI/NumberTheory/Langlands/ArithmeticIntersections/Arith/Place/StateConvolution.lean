module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PureState
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
public import OAI.NumberTheory.Langlands.LMS.Convolution
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# Extreme states give displacement convolution
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open Geometry.Langlands Probability.Langlands

open scoped Ac

variable {R : Arith} {v : R.Place} {f : R.C → ℝ}

open _root_.MeasureTheory

theorem StateModel.disp_eq (m : v.StateModel f) (hf : v.IsState f)
    {A : Row R.B} (x y : v.Lat A.bdl) :
    hf.disp x y =
      ENNReal.ofReal A.dim • displacement (m.hom x.inRaw) (m.hom y.inRaw) := by
  have : IsFiniteMeasure (ENNReal.ofReal A.dim • displacement (m.hom x.inRaw) (m.hom y.inRaw)) :=
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..)⟩
  refine hf.disp_eq x y ((integrable_displacement ..).smul_measure (by simp)) ?_
  intro t
  rw [callPayoff_smul_measure, callPayoff_displacement, ENNReal.toReal_ofReal A.dim_pos.le,
    ← m.hom.map_shift, ← Lat.inRaw_shift, gap, ← m.hom.map_inf, ← Lat.inRaw_inf, m.value, m.value,
    mul_sub, mul_div_cancel₀ _ A.dim_ne_zero, mul_div_cancel₀ _ A.dim_ne_zero,
    IsState.call, inf_comm y]

theorem Eval.disp_eq_displacement [LMS.RevalueAPI.{0}] (e : v.Eval)
    {A : Row R.B} (x y : v.Lat A.bdl) :
    e.disp x y = ENNReal.ofReal A.dim • displacement (e.pt x) (e.pt y) :=
  e.isState.model.disp_eq e.isState x y

theorem IsState.disp_zero (hf : v.IsState f) {A : R.Bundle} (h : A.rank = 0)
    (x y : v.Lat A) : hf.disp x y = 0 := by
  rw [← Measure.measure_univ_eq_zero]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hf.disp_univ, h, ENNReal.ofReal_zero]

private theorem StateModel.disp_tensor (m : v.StateModel f) (hf : v.IsState f)
    (hc : m.system.Convolution) {A B : Row R.B}
    (x y : v.Lat A.bdl) (a b : v.Lat B.bdl) :
    hf.disp (x.tensor a) (y.tensor b) = (hf.disp x y).conv (hf.disp a b) := by
  refine (m.disp_eq (A := A * B) hf (Lat.tensor (B := B.bdl) x a)
    (Lat.tensor (B := B.bdl) y b)).trans ?_
  rw [Row.dim_mul, ← Lat.mul_inRaw, ← Lat.mul_inRaw,
    m.hom.map_mul, m.hom.map_mul, hc _ _ _ _]
  symm
  rw [m.disp_eq hf x y, Measure.conv_smul_left, Measure.conv_comm,
    m.disp_eq hf a b, Measure.conv_smul_left, Measure.conv_comm,
    ENNReal.ofReal_mul A.dim_pos.le, mul_smul]

theorem IsState.tensorizes_of_extreme [LMS.RevalueAPI.{0}] [LMS.DichotomyAPI.{0}]
    (H : LMS.ConvolutionAPI.{0}) (hf : v.IsState f) (he : v.IsExtremeState f) :
    hf.Tensorizes := by
  intro A B x y a b
  have e : (A.tensor B).rank = A.rank * B.rank := R.rank_tensor ..
  have ha : 0 ≤ A.rank := R.rank_nonneg _
  have hb : 0 ≤ B.rank := R.rank_nonneg _
  rcases ha.eq_or_lt with ha | ha
  · rw [hf.disp_zero (by rw [e, ← ha, zero_mul]), hf.disp_zero ha.symm]
    simp
  rcases hb.eq_or_lt with hb | hb
  · rw [hf.disp_zero (by rw [e, ← hb, mul_zero]), hf.disp_zero hb.symm]
    simp
  exact hf.model.disp_tensor (A := A.row ha) (B := B.row hb) hf
    ((H _).mpr (hf.model.pure he)) x y a b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
