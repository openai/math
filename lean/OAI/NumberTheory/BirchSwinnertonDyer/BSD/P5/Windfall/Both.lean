module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Encore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price.ArchPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Supply
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Bootstrap

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

/-- A bound covering both continuation thresholds. -/
def Enough (C : Context) (P : Primary) (x : ℝ) : Prop :=
  P.Low →
  (∃ j : ℝ, 2 ≤ j ∧ j ≤ x ∧ (C.R.kit P).Reach j id) ∧
  (∃ j : ℝ, 2 ≤ j ∧ j ≤ x ∧ (C.R.kit P).Encore j)

variable (C : Context) (P : Primary)

theorem enough_exists : ∃ x, Enough C P x := by
  by_cases low : P.Low
  · obtain ⟨i,hi,reach⟩ := Trial.prepared C.R P low
      (C.R.kit_laws_low P low) (C.R.kit_cheapCrop P) (0:ℝ)
    obtain ⟨j,hj,-,encore⟩ := Trial.encore_low C.R P low
    exact ⟨max i j, fun _ =>
      ⟨⟨i,hi,le_max_left ..,reach⟩, ⟨j,hj,le_max_right ..,encore⟩⟩⟩
  · exact ⟨0, fun h => (low h).elim⟩

def both : ℝ := (enough_exists C P).choose

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
