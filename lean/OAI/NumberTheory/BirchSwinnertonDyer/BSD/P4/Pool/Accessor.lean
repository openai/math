module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Coords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Coords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Exists

/-!
Lie coordinate accessor.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory Module Common

variable {C : Context} (P : Pool C)
variable {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)

theorem lie_eq : P.lie M = (P.exists_lie M).choose := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
