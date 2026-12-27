module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Pigment
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Dye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Dye

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
open P2 Track

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}

public theorem seeds_eq (M : Refinement R z c p) : M.seeds = harvest R z c p := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
