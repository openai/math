module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Request

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Bridge.Bridge


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
open P2

variable (R : Realization) [R.World]

theorem has_zero_low (P : Primary) (lo : P.Low) : Has R P := by
  exact Bridge.has R P lo (interpolates R P lo)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
