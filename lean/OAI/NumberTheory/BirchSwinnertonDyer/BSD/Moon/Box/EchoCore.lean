module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.EchoPoints
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Chi

/-!
# Statement of the trace formula

See `EchoAPI.lean` for the theorem.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
open CategoryTheory

variable {k : Type} [Field k] [Finite k] {X : Land}

/-- The trace formula (geometric Frobenius combined with the endomorphism `t`,
compact supports). -/
def TraceFormula (p : Nat.Primes) (f : X ⟶ spec k) {A : Box X} (t : A ⟶ A) : Prop :=
  chi p (km f t) = ∑ᶠ s : Moon.Sections f, chi p (pb s.1 t)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
