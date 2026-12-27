module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Grid

/-!
# Laws for the concrete operator system

Apply `lie_laws_of_round` with the rounding estimate `rank_round`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

public theorem lie_laws (R : Realization) (p : Nat.Primes) : (R.lie p).Laws := by
    refine R.lie_laws_of_round p ?_
    intro a b _ _ X k s t h
    exact R.rank_round X _ s t (by simpa only [Nat.cast_pow] using h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
