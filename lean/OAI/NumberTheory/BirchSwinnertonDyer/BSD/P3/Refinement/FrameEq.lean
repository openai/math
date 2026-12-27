module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Wide
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Frame

/-! Bridge to the opaque light frame. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Refinement
open P2 Log Track

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p)

theorem fromCloth : M.fplus = (cloth M).level := by
  rfl

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
