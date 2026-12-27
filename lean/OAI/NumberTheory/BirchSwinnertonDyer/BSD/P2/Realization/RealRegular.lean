module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealStage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Fit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealTrained

/-!
# Geometric jets widen well
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open BSD.P3 Jets

variable (R : Realization) [R.World]

theorem regularWith (D : R.Rect) (x : ℝ) (m : ℕ) [NeZero m]
    (j : JetIndex) (h : j.1.P.Fit) :
    (R.theatreWith D x m).Regular j := by
  exact (R.trainedWith D x m).regular j h

theorem regular (x : ℝ) (m : ℕ) [NeZero m]
    (j : JetIndex) (h : j.1.P.Fit) :
    (R.theatre x m).Regular j :=
  R.regularWith .base x m j h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
