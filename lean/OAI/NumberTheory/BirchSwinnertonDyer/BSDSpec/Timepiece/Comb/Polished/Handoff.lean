module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.ValveAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Additive

/-!
# Recovery modulo the arguments internal to a Valve
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Timepiece

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] {X : C}
  {p : Nat.Primes} {G : Grid (End X)}

theorem Polished.handoff (T : Polished p G)
    (h : [Nontrivial (End X)] → [CharP (End X) p] →
      ∀ V : Valve (enamel p) G, V.Anchors) :
    T.Recovers := by
  exact T.of_anchors h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
