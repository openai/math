module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Fare.Fare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Fare.FaresImpl

/-!
# Scalar price results
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop

theorem Frozen.fares {C : Context} {ι : Type} {u : ι → ℝ} {D : ι → Backdrop C}
    (d : Frozen u D) : Fare.Menu u D := by
  exact Fare.menu d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
