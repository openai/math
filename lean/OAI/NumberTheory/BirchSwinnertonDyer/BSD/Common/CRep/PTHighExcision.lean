module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.DiscSquare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CommSq.HCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh.ExcisionImpl

/-!
# Excision for added places
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory

variable {R : Type} [CommRing R] {S T : Finset Nat.Primes}

/-- Compact Euler product is unchanged upon enlarging S. -/
theorem card_Hc_enlarge {K : Type} [Field K] [NumberField K] [Places K]
    (M : CRep R (GalS K S)) [DiscreteTopology M]
    (hM : Admissible S M) (r : Ref K) (h : S ⊆ T) :
    Nat.card (M.Hc r 1) * Nat.card (M.Hc r 3) * Nat.card ((M.enlargeS h).Hc r 2) =
      Nat.card ((M.enlargeS h).Hc r 1) * Nat.card ((M.enlargeS h).Hc r 3) *
        Nat.card (M.Hc r 2) := by
  exact PTHigh.card_enlarge M hM r h

/-- Excision at a single prime, for ℚ. -/
theorem discSquare_hCart (M : CRep R (GalS ℚ S)) [DiscreteTopology M]
    (hM : Admissible S M) (r : Ref ℚ) (v : FPlace ℚ) (hv : v.p ∉ S) :
    (CommSq.mk (M.discSquare r v hv (Finset.subset_insert v.p S))).HCart := by
  exact PTHigh.disc_hCart M hM r v hv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
