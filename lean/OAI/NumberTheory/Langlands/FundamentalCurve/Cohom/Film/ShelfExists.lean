module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Shelf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.ChartExists

/-!
# Building the chart system
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} (k : Film i t)

theorem shelf_exists (d : Anchor) [R.Coherent] [k.Ready] [HasDenseExtensions.{0}] :
    Nonempty (k.Shelf d) := by
  let c (w r) := (k.chart_exists d r w).some
  choose proj ok using fun w r => (c w r).project_exists
  choose res passes_res using fun w b =>
    (c w (side b)).passes_of (c w both) (edge d (!b)) (toBoth b w) (by
      cases b
      · exact k.left_roll d w
      · exact k.right_roll d w)
  choose rad passes_rad using fun p r {u v} (h : u ≤ v) =>
    (c u r).passes_of (c v r) p (r.mono h) (k.step_roll d p r h)
  exact ⟨⟨c,proj,ok,res,passes_res,rad,passes_rad⟩⟩
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
