module

public import OAI.NumberTheory.Langlands.EN.World.FlagDegree
public import OAI.Combinatorics.Langlands.FlagLayerTheorem.FlagLayerAPI
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Emitter minimizers on the score side
-/

public section
namespace OAI.NumberTheory.Langlands.EN.World

open Combinatorics.Langlands Geometry.Langlands

variable {K : LabelKit} {V : Type}
variable [EmSceneTheorem] [RecognitionAPI.{0}] [EmJointTheorem]
  [FlagLayerTheorem.{0}]
variable (W : World K V) [GoodWorld W]
variable {P : ALab.Plan K} {hr : RatesOK W.gen P.N} (g : (emScene W.gen P hr).Indicators)
variable {S : RefSpec V} (hs : S.Valid W.wt) {X : P.rows.Obj} {z}
  (hz : W.ClosedRefs S (P.label X) z)

theorem lovasz_costFlag (x : Score2 (Sb (g.gen X))) :
    (W.costFlag g hs hz).degree.lovasz x = -W.cost S z (g.genState x) := by
  rw [FlagLayerTheorem.lovasz, costFlag_apply]

theorem lovasz_flagDegree (x : Score2 (Sb (g.gen X))) :
    (W.flagDegree g X).degree.lovasz x = -W.height (g.genState x) := by
  rw [FlagLayerTheorem.lovasz, flagDegree_apply]

theorem minimizer_eq :
    W.minimizer S z = g.genState (W.costFlag g hs hz).degree.hn2 := by
  symm
  apply (W.isHN hs z).unique
  obtain ⟨x, hx⟩ := (g.chart.range ▸ hz.min_mem hs :
    W.minimizer S z ∈ Set.range g.genState)
  rw [← hx]
  have eq (a : Score2 (Sb (g.gen X))) :
      W.costFlag g hs hz a - ↑(dist a 0 ^ 2 / 2 : ℝ) = -obj (W.cost S z) (g.genState a) := by
    rw [obj, costFlag_apply, ← g.chart.dist, g.chart.zero]
    exact (EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))).symm
  rw [← EReal.neg_le_neg_iff, ← eq, ← eq]
  exact FlagLayerTheorem.optimal ..

end OAI.NumberTheory.Langlands.EN.World
