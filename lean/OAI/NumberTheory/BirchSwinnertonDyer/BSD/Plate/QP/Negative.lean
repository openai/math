module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cabin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.CoupledOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Cup

/-!
# Negativity in degree 1, twist ≥2
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP

public theorem cordOne_negative (X : QP ℚ) (m : ℕ) (hm : 2 ≤ m) :
    (X.cordOne.twist m).Negative := by
  have h := (X.cordNQ_coupled 1).twist m
  refine ⟨h.honest,?_⟩
  erw [← h.H]
  exact X.realizeN_f_eq_bot _ (n := 1) (i := 0 + m) (by omega)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
