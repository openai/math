module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Finite

/-!
# Adic tensor
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

theorem Adic.tensor {X : Land} {A B : Box X} {p : Nat.Primes}
    (a : Adic p A) (b : Adic p B) :
    Adic p (A ⊙[p] B) :=
  ⟨fun x => (a.cofin x).tensor (b.cofin x), a.strat.tensor p b.strat⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
