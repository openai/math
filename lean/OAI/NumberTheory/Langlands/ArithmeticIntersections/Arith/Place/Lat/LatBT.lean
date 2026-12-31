module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatLattice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMoveDegree
public import OAI.NumberTheory.Langlands.BTMetric
public import OAI.NumberTheory.Langlands.BTBasic
import Mathlib.Tactic.FieldSimp

/-!
# BT geometry of lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat

open scoped Ac

variable {R : Arith} {v : R.Place} {A : R.Bundle} (x : v.Lat A)

instance : BT (v.Lat A) := BT.ofBounded A.rank (R.rank_nonneg _) move
  (fun _ => Lat.ext (Form.shift_zero ..))
  (fun _ _ _ => Lat.ext (Form.shift_shift ..))
  (fun h k => Form.shift_mono v h k)
  (fun _ _ => by
    rw [rank_eq, rank_eq, form_move, Form.deg_shift, Bundle.rank]
    have := v.weight_pos
    field_simp
    ring)
  (fun x y => let ⟨_, t, _, h⟩ := y.near_pair x; ⟨t, h⟩)

instance : MetricSpace (v.Lat A) := BT.metricSpace _
instance : BTMetric (v.Lat A) := by unfold instMetricSpace; infer_instance

@[simp] theorem mass : BT.mass (v.Lat A) = A.rank := rfl

@[simp] theorem form_shift (t : ℝ) :
    (BT.shift x t).form = x.form.shift v t := rfl

theorem scalarLat_eq (t : ℝ) :
    v.scalarLat A t = BT.shift 0 t := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
