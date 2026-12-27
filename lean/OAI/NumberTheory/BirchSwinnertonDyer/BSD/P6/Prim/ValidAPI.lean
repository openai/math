module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Valid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof.RayProof

/-!
# Ray criterion (API)
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Palette]

theorem exists_valid : ∃ d, Valid d := by
  exact RayProof.exists_valid

theorem exists_inert (S : Finset Primes) : ∃ q ∉ S, IsInert q := by
  exact RayProof.exists_inert S

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
