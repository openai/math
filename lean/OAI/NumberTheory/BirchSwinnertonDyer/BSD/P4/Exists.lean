module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry.Harvest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Exists


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open BSD.P2

theorem Model.exists_full_on (R : Realization) [R.World] {T : Set ℝ} (hT : T.Countable) :
    ∃ M : Model R, M.Full ∧ T ⊆ M.axes := by
  exact Foundry.harvest R hT

theorem Model.exists_full (R : Realization) [R.World] : ∃ M : Model R, M.Full := by
  obtain ⟨M,h,_⟩ := Model.exists_full_on R Set.countable_empty
  exact ⟨M,h⟩

theorem Context.exists (b : ℝ) (hb : 0 < b) : ∃ C : Context, C.R.b = b := by
  obtain ⟨R, h, rfl⟩ := Realization.exists_world b hb
  obtain ⟨M, hm⟩ := Model.exists_full R
  exact ⟨⟨R, M⟩, rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
