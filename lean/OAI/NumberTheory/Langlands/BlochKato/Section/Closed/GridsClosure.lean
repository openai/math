module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure
public import OAI.NumberTheory.Langlands.BlochKato.Slate.Grids
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SlateTrial
import OAI.NumberTheory.Langlands.BlochKato.Slate.SlateGrids
import OAI.NumberTheory.Langlands.BlochKato.Slate.Slate
import OAI.NumberTheory.Langlands.BlochKato.HS.Ledger.Settle

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Closed

theorem grids : Slate.Grids := by
  exact {
    trial F _ := F.trial_build
    project S := S.projection_build
    ledger_valid := Slate.ledger_build _ (Slate.projection_build _)
  }

scoped instance slate : Slate.API := by
  exact Slate.api_of_grids grids HS.Ledger.theorem_of_gridAPI

end OAI.NumberTheory.Langlands.BlochKato.Section.Closed
