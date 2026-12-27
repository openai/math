module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cartier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MuS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTBoundsImpl

/-!
# Numerical bounds toward Poitou–Tate

These results are upstream of the Euler characteristic computations.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

theorem card_H_local_two {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (M : CRep ℤ (GalAbs F)) [DiscreteTopology M] [Finite M]
    {n : ℕ} [NeZero n] (k : KilledBy n M) :
    Nat.card (M.H 2) = Nat.card ((M.cartier (muRep F n)).H 0) := by
  exact PTBoundsImpl.local_two M k

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (M : CRep ℤ (GalS K S)) [DiscreteTopology M] [Finite M] (r : Ref K)
    {n : ℕ}

theorem card_Hc_three (hn : SupportedOn S n) (k : KilledBy n M) :
    Nat.card (M.Hc r 3) = Nat.card ((M.cartier (muS K n hn)).H 0) := by
  exact PTBoundsImpl.global_three M r hn k

theorem card_Hc_two_ge (hn : SupportedOn S n) (k : KilledBy n M) :
    Nat.card ((M.cartier (muS K n hn)).H 1) ≤ Nat.card (M.Hc r 2) := by
  exact PTBoundsImpl.global_two M r hn k

theorem card_ker_locH_two_ge (hn : SupportedOn S n) (k : KilledBy n M) :
    Nat.card ((M.cartier (muS K n hn)).locH r 1).hom.ker ≤
      Nat.card (M.locH r 2).hom.ker := by
  exact PTBoundsImpl.ker_two M r hn k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
