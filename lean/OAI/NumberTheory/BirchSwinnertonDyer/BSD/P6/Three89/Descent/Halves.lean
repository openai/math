module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent.Setup

/-! # No rational two-torsion, via the common cubic -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent

theorem no_two (x : E.pts ℚ) (h : 2 • x = 0) : x = 0 := by
  exact no_half x h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent
