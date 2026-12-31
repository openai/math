module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalTensorMin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EdgeLocal
import OAI.Probability.Langlands.Call
import Mathlib.MeasureTheory.Integral.Prod

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open Probability.Langlands
open Set _root_.MeasureTheory
open scoped Ac
variable {R : Arith} {v : Place R} {A : R.Bundle} {x y : v.Lat A}
variable [EvalSimplex] (e : v.Eval) {X : R.C}

private theorem trace_disp (h : x.Edge y X) {t : ℝ} (ht : 0 ≤ t) :
    e.trace X t = (∫ z, z ∂e.disp x y) - callPayoff (e.disp x y) t := by
  let p := v.scalarLat R.unit (-t)
  let q := v.scalarLat R.unit 0
  have k : p.Edge q (v.window (-t) 0) := by
    have g := Lat.Edge.scalar v (-t) 0 R.unit
    rw [min_eq_left (neg_nonpos.mpr ht), reduce_obj] at g
    exact g.iso (tLUnit _)
  have eq : BT.shift p t = q := by simp [p, q, Lat.scalarLat_eq]
  rw [trace, reduce_obj, e.tensor_len_min h k, integral_prod, callPayoff,
    ← integral_sub (f := fun z => z) (g := fun z => max (z-t) 0) (e.integrable_disp x y)
      (((e.integrable_disp x y).sub (integrable_const t)).sup (integrable_const 0))]
  · apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    trans (∫ _, min z t ∂e.disp p q)
    · apply integral_congr_ae
      filter_upwards [e.le_ae_disp p q eq.le, e.ae_disp_le p q eq.ge] with z' a b
      rw [le_antisymm b a]
    rw [integral_const, e.disp_univ, show R.unit.rank = 1 from R.rank_unit, one_smul]
    change min z t = z - max (z-t) 0
    rcases le_total z t with h'|h'
    · rw [min_eq_left h', max_eq_right (sub_nonpos.mpr h'), sub_zero]
    · rw [min_eq_right h', max_eq_left (sub_nonneg.mpr h'), sub_sub_cancel]
  · exact ((e.integrable_disp x y).comp_fst _).inf ((e.integrable_disp p q).comp_snd _)

public theorem slope_eq_edge_tail (h : x.Edge y X) {t : ℝ} (ht : 0 ≤ t) :
    e.slope X t = (e.disp x y).real (Ioi t) := by
  have hd := ((callSecants_callPayoff (e.integrable_disp x y)).right t).const_sub
    (∫ z, z ∂e.disp x y)
  rw [neg_neg] at hd
  rw [slope, max_eq_left ht]
  exact (hd.congr (fun s hs => trace_disp e h (ht.trans ((mem_Ioi.mp hs).le))) (trace_disp e h ht)).derivWithin
    (uniqueDiffWithinAt_Ioi t)

public theorem tensor_len_slope {Y : R.C} (hx : v.IsLocal X) (hy : v.IsLocal Y) :
    e.len (X ⊗ₒ Y) = ∫ t in Ioi 0, e.slope X t * e.slope Y t := by
  obtain ⟨_, _, _, h⟩ := hx.exists_edge
  obtain ⟨_, _, _, k⟩ := hy.exists_edge
  rw [e.tensor_len_tail h k]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' := (mem_Ioi.mp ht).le
  dsimp only
  rw [e.slope_eq_edge_tail h ht', e.slope_eq_edge_tail k ht']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
