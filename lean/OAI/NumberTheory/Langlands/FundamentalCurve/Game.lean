module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.MillAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Stamp
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Table
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Upstream
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mill
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Vault
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Gates

/-!
Closure, graph gates and game results.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Tower.Level

theorem HaveMill.proved : HaveMill := by
  exact ⟨gameMill⟩

attribute [local instance]
  gameLevelScores gameHaveCompact gameMill haveCylRules

/-- `fc:gates:construction`, `fc:gates:splitting`. -/
theorem Tower.Level.gateResults {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) : L.GateResults := by
  exact gateResults_of_vault L.gameVault

attribute [local instance]
  gameLambda
  gamePack gameTable gameRich gameCompactifies

theorem HaveGame.proved : HaveGame := by
  exact { playing := fun L => L.playing_of_gates L.gateResults
          graphs := full.graphs_of_gates full.gateResults }

end OAI.NumberTheory.Langlands.FundamentalCurve
