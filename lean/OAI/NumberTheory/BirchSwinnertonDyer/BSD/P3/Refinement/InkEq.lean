module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Dye
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Palette

/-! Accessor for `ink`. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
variable {R : P2.Realization} [R.World] {z : ℝ} {c p : Nat.Primes} (M : Refinement R z c p)

theorem ink_eq : M.ink = M.dye.ink := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
