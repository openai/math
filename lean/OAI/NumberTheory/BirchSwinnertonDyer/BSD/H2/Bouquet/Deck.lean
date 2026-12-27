module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Dyadic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Realization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Deck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Binary.Sound


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open H.Bundles P2 P2.H

theorem Bouquet.nonempty_bitDeck {P : Places} {G : Rig} {σ : Count.Scale}
    {S : Anchored P G σ} (Q : Bouquet S)
    (h : ∀ X, HasDyadic (Q.set none X))
    {A : Arith.{0}} (r : Horizontal S.toSystem S.h A) :
    Nonempty (BitDeck A) := by
  exact Binary.build Q h r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
