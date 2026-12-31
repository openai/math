module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Recognized.License
public import OAI.NumberTheory.Langlands.LatticeModifications.Shake
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Lantern
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Outpost.ShakeClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Strong
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay

/-!
# Ordinary probe credentials

Closure for P5 appointment at sufficiently late dates.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

theorem trial_rq : RankQuotients.{0} := by
  exact rankQuotients

variable [Zenith]

theorem trial_scope (t : HalfDay) : ScopeAPI t.W.T := by
  exact Athena.Credible.scope

theorem recognized : ∀ᶠ t in season, OTrial.Recognized t.W.toPallas := by
  filter_upwards [promenade, tendsto_day.eventually Day.ecology] with t p eco
  exact ⟨inferInstance, p, fun d hd => eco.income (t.W.really (.mk d hd))⟩

theorem trial_shakes :
    ∀ᶠ t in season, ∀ d hd, (t.W.o d hd).Shakes (t.W.scope d hd) := by
  refine Eventually.of_forall fun t d hd => ?_
  have mem := t.W.member d.p d.eval
  exact @Outpost.shakes _ _ _ _ _ _ _ (t.W.o d hd) (t.W.scope d hd) mem.vocal mem.choir

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
