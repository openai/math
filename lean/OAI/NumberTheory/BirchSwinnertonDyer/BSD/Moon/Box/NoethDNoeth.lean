module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.NoethCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HDefs

/-!
Derived noetherianity.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

variable {X : Land}

/-- Bounded noetherian cohomology. -/
def DNoeth (A : Box X) : Prop :=
  Noeth A.H

theorem DNoeth.noeth {A : Box X} (a : DNoeth A) : Noeth A.H := a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
