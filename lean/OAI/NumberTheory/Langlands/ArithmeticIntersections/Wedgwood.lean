module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Bisque
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.EN.ReplicationAPI
public import OAI.NumberTheory.Langlands.EN.RepSwapAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Casting
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Brush
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Celadon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Glaze
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.FurnaceReady
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.FurnaceGroups
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Kiln.KilnBlue
import OAI.NumberTheory.Langlands.EN.PrintWorld.WorldPrintDensity
import OAI.NumberTheory.Langlands.ProxReplication
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-! # Gaussian lift validity -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open _root_.Filter _root_.Topology

theorem dense_rowCost {R : Arith} [Full R] {A : Row R.B} (hA : A.bdl.Neutral) :
    Dense {x : R.generic A | R.rowCost x < ⊤} := by
  intro x
  have hn : A.bdl.degree.hn.L2 := by
    rw [(R.neutral_degree hA).hn_eq_zero]
    exact (0 : Score2 A.bdl.Cut).l2
  refine mem_closure_of_tendsto (R.tendsto_proxAt hn x) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  show R.rowCost (R.proxAt t x) < ⊤
  rw [(R.isProxSupport hn ht x).eq]
  exact EReal.coe_lt_top _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
open Arith EN
attribute [local instance] Stock.evalPure

variable [HaveSun] [Equipment] {K : LabelKit} {o : Loom K} {B : Base}
    [Full B.R] [Stock B.R] {S : Stage B o} (h : S.Valid)
    [LMS.JTheory.{0}]

theorem density (A) :
    Dense {x : State h.draft.sky.gen A | h.draft.sky.height x < ⊤} := by
  let f : Empty → B.R.Place := Empty.elim
  have hc : Pairwise fun i j => (f i).Coprime (f j) := fun i => i.elim
  have := (h.world_law f hc).cone
  exact PrintWorld.density (h.world_ok f 1) (Stock.theory f hc).toGood (h.mapsMin f hc 1)
    (dense_rowCost ((S.regs 1).neutral A))

variable [ReplicationResults] [RepSwapResults]

theorem blue : h.draft.sky.Blue := by
  have := h.ready
  have := h.groups
  exact h.kiln.blue o.grid h.density

theorem good [Ambient B.R] : h.draft.lift.Good where
  blue := h.blue
  height t := h.height t
  reg_iff t := h.reg_iff t
  sections t := h.sections t
  eval t _ e := h.eval t e
  squareGen := h.squareGen
  squareLoc := h.squareLoc
  squareFiber := h.squareFiber
  pairLaw t := h.pairLaw t
  level t _ x _ := h.level t x
  genLaw t := h.genLaw t
  fiberLaw t _ e := h.fiberLaw t e
  solar t v := h.solar t v
  restrict t _ _ a := h.restrict t a
  mapsMin f hc := h.mapsMin f hc

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
