module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Positive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Class
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllipticImpl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open P6 P4

variable (E : EC ℚ) (n : ℕ) (hn : 2 ≤ n)
    (S : Finset Nat.Primes) (p : Nat.Primes) (hp : p ∈ S)
include hn hp

theorem local_determinant :
    (E.cof.shift n).feeP p ((SampleSeed.ell E).bp n p) +
        ∑ q ∈ S.erase p, (E.cof.shift n).feeAway p q =
      padicValRat p ((∏ q ∈ S, E.pFactor q n) /
        ((∏ q ∈ S, E.pFactor q (-(n : ℤ))) *
          (E.conductor : ℚ)^n * (n - 1).factorial * n.factorial)) := by
  exact E.local_determinant_impl n hn S p hp

/-- The ordinary exponent in terms of magnitude of the global columns. -/
theorem drop {ι : Type} (z : ι → GalAbs ℚ → E.cofShape → ℚ_[p]) :
    (E.cof.shift n).drop ((SampleSeed.ell E).δ n) S p z ((SampleSeed.ell E).bp n p) =
    - (E.cof.shift n).Mag S p z +
      padicValRat p ((∏ q ∈ S, E.pFactor q n) /
        ((∏ q ∈ S, E.pFactor q (-(n : ℤ))) *
          (E.conductor : ℚ)^n * (n - 1).factorial * n.factorial)) := by
  rw [Coeff.drop_eq_of_mem _ _ _ _ _ _ hp, E.local_determinant n hn S p hp,
    sub_eq_add_neg, add_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
