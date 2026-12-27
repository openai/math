module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl.Impl

/-!
# Arithmetic input to deck descent
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
open Common

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]

theorem sourceGood_disc (M : CRep R (Multiplicative ZHat)) [Finite M] [DiscreteTopology M]
    (ι : Multiplicative ZHat →ₜ* G) (hi : Function.Injective ι) :
    SourceGood M ι (.id _) False := by
  exact SourceImpl.disc M ι hi

theorem sourceGood_laur (p : Nat.Primes) (M : CRep R (GalAbs ℚ_[p]))
    [Finite M] [DiscreteTopology M]
    (ι : GalAbs ℚ_[p] →ₜ* G) (hi : Function.Injective ι) (h : ¬ p.val ∣ Nat.card M) :
    SourceGood M ι (localDegreeMap _) True := by
  exact SourceImpl.laur p M ι hi h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
