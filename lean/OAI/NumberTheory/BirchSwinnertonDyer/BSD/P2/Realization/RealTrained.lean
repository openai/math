module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealStage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealFactorial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Trained
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Training

/-! # The synthetic model matches the literal model -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

variable (R : Realization) [R.World]

theorem trainedWith (D : R.Rect) (x : ℝ) (m : ℕ) [NeZero m] :
    (R.theatreWith D x m).Trained R.factorial := by
  exact R.trainedWith_impl D x m

theorem trained (x : ℝ) (m : ℕ) [NeZero m] :
    (R.theatre x m).Trained R.factorial :=
  R.trainedWith .base x m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
