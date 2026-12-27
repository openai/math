module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Pass
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Agreement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Agreement

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Refinement
open P2 Log Track

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p)

theorem agree_eq (n) : M.agree n = M.forward M.fromCloth n := by
  rfl

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
