module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Both

/-!
# Continuation thresholds

The theorem [limit_eq](Full.lean) identifies `limit` with `both`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4

public noncomputable def limit (C : Context) (P : Primary) : ℝ := by
  exact both C P

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
