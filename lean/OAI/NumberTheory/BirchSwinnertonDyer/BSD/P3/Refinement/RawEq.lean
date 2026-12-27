module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.KappaKnot
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Kappa
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Kappa

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

variable {R : P2.Realization} [R.World] {z : ℝ} {p : Nat.Primes}
  (M : Refinement R z p p)

theorem kappaRaw_eq (n) : M.kappaRaw n = M.knot n := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
