module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Readback
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Marks

/-!
# Positive fullness from the ledger

Independence of *any* pair of carried columns forces the expected
dimension for the pool of strict cocycles with the local conditions.
Crucial for n = 1: the set of primes omitted in these columns
need not contain those omitted in the ledger.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {p : Primes} {S T : Finset Primes} {n : ℕ} {y : E.cofShape → ℤ}
  {b : ℤ_[p]} {z : Γ → E.cofShape → Λ p}
  {D : Screen (Λ p) (Γ × E.cofShape)} {h : Λ p}

public theorem Ledger.sluice (f : E.Ledger S n y D b z h) (hn : 0 < n)
    (hi : LinearIndependent ℚ_[p] (E.carried T n y z)) :
    (E.cof.shift n).Frost p := by
  exact sluice_impl f hn hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
