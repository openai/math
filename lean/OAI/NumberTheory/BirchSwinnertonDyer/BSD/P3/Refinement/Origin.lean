module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin.Vanishing

/-! # Origin criterion -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
open Origin P2

theorem origin {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
    (M : Refinement R z p p) (n : ℕ) (B : AxBlock (Axis z) Unit) :
    Criterion M n B := by
  exact calibration n M B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
