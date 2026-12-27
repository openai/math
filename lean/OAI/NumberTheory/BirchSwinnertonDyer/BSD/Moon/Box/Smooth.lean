module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pred
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Relay

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Moon.Box

/-- Lisse cohomology of a smooth proper family. -/
theorem R_lisse {X Y : Land} {f : X ⟶ Y} {p : Nat.Primes}
    (v : Y.Inv p) (hs : SM f) (hf : Proper f) :
    Lisse (R f (U p X)) := by
  exact R_lisse_impl v hs hf

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
