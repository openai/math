module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EchoCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Release

/-!
# Trace formula

Compact supports; also in fibers.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
open CategoryTheory
variable {k : Type} [Field k] [Finite k] {p : Nat.Primes} {X Y : Land}
  {A : Box X} {t : A ⟶ A}

/-- Compact support trace of geometric Frobenius combined with an endomorphism,
as a sum of local traces. -/
theorem trace_formula {f : X ⟶ spec k} (v : (spec k).Inv p) (hf : Compact f)
    (hA : Adic p A) (ht : Deg 0 t) :
    chi p (km f t) = ∑ᶠ s : Moon.Sections f, chi p (pb s.1 t) := by
  exact Echo.formula v hf hA ht

/-- Fiber trace formula. -/
theorem trace_fiber {f : X ⟶ Y} (v : Y.Inv p) (hf : Compact f)
    (hA : Adic p A) (ht : Deg 0 t) (a : spec k ⟶ Y) :
    chi p (pb a (km f t)) = ∑ᶠ s : Samples f a, chi p (pb s.1 t) := by
  exact Echo.samples v hf hA ht a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
