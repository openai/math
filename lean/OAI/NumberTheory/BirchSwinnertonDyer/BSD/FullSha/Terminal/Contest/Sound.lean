module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Contest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Contest.Alloy

/-!
# Soundness of threshold-deficit contests
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal
open BSD.SharedCat BSD.P2 BSD.P2.H
open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory

variable {A : Arith} [Shifts A] [H.Good A]

/-- The blend theorem. There exists a convex Lipschitz function
on safe flags, bounded below by challenge values and above on
landed series by fee budgets; see `Contest.Sound`. -/
theorem Contest.sound {V M : A.C} [Neutral V] [Neutral M] {ι : Type} [Fintype ι]
    (C : Contest V M ι) (T : Tape A) [T.Good] (K : Level) :
    C.Sound T K := by
  exact C.hearth_sound T K

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal
