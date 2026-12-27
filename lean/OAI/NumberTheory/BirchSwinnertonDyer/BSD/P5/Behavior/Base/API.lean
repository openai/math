module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.All


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior

variable {P : ℂ → ℝ} {L : ℂ → ℂ} {ρ : ℝ} {r : ℕ} {B : ℝ}

theorem Base.arriving (h : Base P L ρ r B) : Arriving L ρ r B := by
  exact h.arriving_proof

theorem Base.global (h : Base P L ρ r B) (hg : FiniteGrowth P) :
    Global P L ρ r B := by
  exact h.global_proof hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior
