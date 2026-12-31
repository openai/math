module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.UpgradeAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Run.UpgradeProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.CriterionClosure
import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.RankUL.ULComplete
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
Closure of the price extension theorem.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

theorem upgradeAPI : UpgradeAPI := by
  let _ := Elim.criterion
  apply Run.upgradeAPI_of
  intro C _ ι U _ V h
  obtain ⟨Z,⟨q⟩⟩ := WireSys.exists_ul U V h
  exact ⟨Z, q.toRankUL.complete, ⟨q⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
