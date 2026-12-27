module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge.Harbor

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge.Assembly

/-!
# Existence of a Harbor

`exists_harbor` applies when S contains p and 3 and the residual
representation is unramified outside S. For a valid box and modes
satisfying `Lit`, `Harbor.synthetic` patches prescribed local lifts.
`Harbor.restore` gives eigensymbols for a prescribed global lift.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge

open Auto

theorem exists_harbor {p : Nat.Primes} (X : Start p) (S : Finset Nat.Primes)
    (hp : p ∈ S) (h3 : prime3 ∈ S) (hu : ∀ q ∉ S, X.r.UnramAt q) :
    Nonempty (Harbor X S) := by
  exact harbor_impl X S hp h3 hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge
