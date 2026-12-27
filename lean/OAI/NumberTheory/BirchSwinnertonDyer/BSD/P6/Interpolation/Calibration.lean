module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.PairLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.RankZero
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Coupled
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.One
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five.Recheck

/-!
# A calibrated pair
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Common

theorem five_checked : Goal (Star.E 5) ∧ Nat.card (Star.E 5).Sha = 1 := by
  have input := pairLaw.calibrate rankZero Star.coupled_seven CAL.one_goal Star.coupled_five
  exact (Five.weaken input.2).checked

theorem five_goal : Goal (Star.E 1) ∧ Goal (Star.E 5) :=
  ⟨rankZero.goal _ Star.coupled_five.zero, five_checked.1⟩

/-- Calibration for any geometrically isogenous pair (given auxiliary). -/
theorem calibrate (T₀ T₁ : EC ℚ) (t : Coupled T₀ T₁) : Goal T₀ ∧ Goal T₁ :=
  pairLaw.calibrate rankZero Star.coupled_five five_goal.2 t

/-- Via one twist. -/
theorem one_twist (E T : EC ℚ) (he : E.Twin T) (ht : T.rank = 0) :
    Goal E :=
  pairLaw.via_one rankZero Star.coupled_five five_goal.2 he ht

/-- Two twists. -/
theorem two_twists (E T₀ T₁ : EC ℚ) (he : E.Twin T₀) (t : Coupled T₀ T₁) :
    Goal E ∧ Goal T₀ ∧ Goal T₁ :=
  pairLaw.via_two rankZero Star.coupled_five five_goal.2 he t

/-- One twist, variant with a different pair. -/
theorem one_twist_of_pair (E T F G : EC ℚ) (p : Coupled F G)
    (he : E.Twin T) (ht : T.rank = 0) :
    Goal E :=
  pairLaw.via_one rankZero p (calibrate _ _ p).2 he ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
