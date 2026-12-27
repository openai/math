module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MarkerJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Zoom

/-!
# Rectangle restriction of global jet fields
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

variable (R : Realization) [R.World]

theorem rect_inf_jetAt {D E : R.Rect} (h : D ≤ E) (x j s) :
    R.rect D ⊓ R.jetAt E x j s = R.jetAt D x j s := by
  exact ZoomImpl.rect_inf_jetAt R h x j s

theorem jetAt_anti (D x j) : Antitone (R.jetAt D x j) := by
  exact ZoomImpl.jetAt_anti R D x j

theorem jetAt_zero (D x j) : R.jetAt D x j 0 = R.rect D := by
  exact ZoomImpl.jetAt_zero R D x j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
