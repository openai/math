module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Assembly.Assembly

/-!
# The finite patching theorem
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)

/-- TW primes of arbitrary height such that any finite stage fills its lit components,
with a linear depth/precision penalty uniform over stages of given size bounds.
In `Setup.lean`, `Patches` fixes the number of auxiliary primes
and the cost function before the height m and the finite set of primes to
avoid are chosen. For given stage bounds b and N and a lit witness of
depth d, `Fills` gives output at every positive precision r satisfying
`cost b N d * r ≤ m`. -/
theorem patch {p : Primes} (X : Start p) (S : Finset Primes) (hp : p ∈ S)
    (hu : ∀ v ∉ S, X.r.UnramAt v) :
    Patches X S := by
  exact Assembly.patch X S hp hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
