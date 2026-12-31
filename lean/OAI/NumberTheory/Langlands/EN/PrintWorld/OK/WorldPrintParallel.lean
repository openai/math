module

public import OAI.NumberTheory.Langlands.EN.PrintWorld.WorldPrint
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.EN.PrintWorld.OK.WorldPrintCost
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.RadialEnd
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.CAT0ParallelSet

/-!
# The two-anchor argument

Even before knowing that the minimizer in the full arithmetic is
a state, we can verify its parallelism by testing against both
signs of the anchor. The costs at those points are known by
compatibility, and sum to zero.
-/

public section

namespace OAI.NumberTheory.Langlands.EN.PrintWorld.OK

variable {K : LabelKit} {V : Type} {C : Ac} [Tensor C] [Rows C]
variable {W : World K V} {D : LMS.ArithSetup C V} {F : SGFun K.groupoid (Row.core C)} {t}
    {P : PrintWorld W D F t}
    [WorldLaw W] {S : RefSpec V} {A : Lab K}

theorem parallel_minimizer (h : P.OK) (hd : D.Good) (hs : S.Valid W.wt) (z : W.Refs S A) :
    GeoParallel (P.gen.line A) (D.minimizer S (P.refs z)) := by
  let x := D.minimizer S (P.refs z)
  let r := ∑ i, S.w i * lon (z i)
  have := hd.cone
  have le (s : ℝ) : -pairing x (P.gen.line A s) ≤ t.val * -(s*r) := by
    have hg : IsHN (D.cost S (P.refs z)) x :=
      (hd.goodHeight (h.neutral A)).isHN_aug (by rwa [h.wt]) _
    have e := hg.support (P.gen.line A s)
    rwa [pairing_comm, Print.line, h.cost, W.cost_anchor, ← EReal.coe_mul, EReal.coe_le_coe_iff] at e
  have ho := (P.gen.isLine A).coneOpposite (P.gen.line_zero A)
  rw [(P.gen.isLine A).parallel_cone (P.gen.line_zero A)]
  refine ⟨ho, le_antisymm (ho.sum_le x) ?_⟩
  linarith [le 1, le (-1)]

end OAI.NumberTheory.Langlands.EN.PrintWorld.OK
