module

public import OAI.NumberTheory.Langlands.EN.RefSpec
public import OAI.NumberTheory.Langlands.Arrows.Scene.Indicators.GenState
public import OAI.NumberTheory.Langlands.EN.Joint
public import OAI.NumberTheory.Langlands.FlagDegree
import OAI.NumberTheory.Langlands.EN.Em.ChartCost
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.Score2.ScoreBT
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Reference costs on full emitter flags

Flag degrees given by negative World cost in generic coordinates, including
negative World height.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.EN.World

open Geometry.Langlands

variable {K : LabelKit} {V : Type}
variable [EmSceneTheorem] [RecognitionAPI.{0}] [EmJointTheorem]
variable (W : World K V) [GoodWorld W]
variable {P : ALab.Plan K} {hr : RatesOK W.gen P.N} (g : (emScene W.gen P hr).Indicators)
variable {S : RefSpec V} (hs : S.Valid W.wt) {X : P.rows.Obj} {z}
  (hz : W.ClosedRefs S (P.label X) z)

/-- Flag degree with references. -/
def costFlag : FlagDegree (Sb (g.gen X)) where
  toFun x := -W.cost S z (g.genState x)
  total := ∑ i, S.w i * lon (z i)
  zero := by rw [g.chart.zero, W.cost_at_zero, neg_zero]
  ne_top x := by simpa using (W.good_cost hs z).ne_bot (g.genState x)
  usc := by
    intro x b hb
    have e (a : EReal) : -a < b ↔ -b < a := by rw [← EReal.neg_lt_neg_iff, neg_neg]
    exact (((W.good_cost hs z).lsc.comp g.chart.continuous) x _ ((e _).mp hb)).mono
      (fun _ => (e _).mpr)
  supermod x y := by
    let := BTMetric.topologicalLattice (Score2 (Sb (g.gen X)))
    have h := g.chart.cost_sort hs hz x y
    rw [add_comm] at h
    have nb := (W.good_cost hs z).ne_bot
    have hn (a b) :
        -(W.cost S z a + W.cost S z b) = -W.cost S z a + -W.cost S z b := by
      rw [EReal.neg_add (.inl (nb _)) (.inr (nb _)), sub_eq_add_neg]
    rw [← hn, ← hn]
    exact EReal.neg_le_neg_iff.mpr h
  addConst x t := by
    rw [g.genState_addConst, W.cost_warm]
    exact EReal.neg_sub (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  scale x r h := by
    rw [g.genState_scale, (W.good_cost hs z).dilate_eq _ h, mul_neg]

theorem costFlag_apply (x : Score2 (Sb (g.gen X))) :
    W.costFlag g hs hz x = -W.cost S z (g.genState x) := rfl

variable (X)

/-- Flag degree without references (negative height). -/
def flagDegree : FlagDegree (Sb (g.gen X)) :=
  W.costFlag g (S := RefSpec.base W.wt ∅) (z := fun _ => 0)
    (by exact RefSpec.valid_base WorldLaw.wt_nonneg ∅) (by
      intro i
      exact (Finset.notMem_empty _ i.property).elim)

theorem flagDegree_apply (x : Score2 (Sb (g.gen X))) :
    W.flagDegree g X x = -W.height (g.genState x) := by
  rw [flagDegree, costFlag_apply, W.cost_zero]

end OAI.NumberTheory.Langlands.EN.World
