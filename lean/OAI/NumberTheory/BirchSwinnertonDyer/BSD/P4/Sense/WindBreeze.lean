module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Path
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ThroughReps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectWire

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BreezeCore

/-!
# Unary wire to sensor

Comparison at sections between the original arithmetic wire and the unary
coefficient sensor. See `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Through` for its action on slots (`flash`).
Here the axis direction is the physical axis, not the pool/name.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.CategoryTheory CategoryTheory P2 P3 Log SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit)

/-- Unary comparison Wire → Γ. -/
@[no_expose] noncomputable def breeze :
    Through (Obj.toReps S.breezeOver) (TMap.ofHom (STw.path p))
      (R.sWire S.dir) (S.X 1) := by
  exact S.breezeCore

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
