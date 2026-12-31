module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Join

/-! # Anchor lines on a valid stage -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid

open Arith ProbabilityTheory

variable {B : Base} {K : LabelKit} {o : Loom K}
  [Arith.Coherent B.R] {S : Stage B o} (h : S.Valid)
include h

theorem anchor_zero (t A) : S.anchor t A 0 = 0 := h.rail.zero _

theorem anchor_line (t A) : IsGeoLine (S.anchor t A) := h.rail.line _

theorem anchor_speed (t A) :
    dist (S.anchor t A 1) 0 ^ 2 = t.val * o.rate A :=
  (h.speed _).trans (o.rate_part ..)

theorem anchor_gaussian (t A r) : displacement 0 (S.anchor t A r) =
    gaussianReal 0 (dist (S.anchor t A r) 0 ^ 2).toNNReal :=
  h.gaussian ..

theorem anchor_clear (t A r) : B.R.rowCost (S.anchor t A r) = 0 :=
  h.clear ..

theorem combines_anchor (A r d) : S.Combines (fun t => S.anchor t A r) d := by
  rw [S.combines_def]
  change B.R.generic.act (o.grid.join S.proto.toSGFun d A)
    (B.R.generic.mul (S.line (o.grid.part d.lhs A) r) (S.line (o.grid.part d.rhs A) r))
      = S.line (o.grid.part d.total A) r
  rw [Grid.join, B.R.generic.act_trans, h.rail.mul]
  exact h.rail.push (o.grid.combine d A) r

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
