module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.Statement

/-!
# Presentation of étale H¹ and H²
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet

open BSDSpec.Kato (Shelf)
open Nat (Primes)

/-- Sheaf condition for direct image. -/
theorem shelf (p : Primes) : Shelf p := by
  exact shelf_proof p

theorem reading_nonempty (p : Primes) (R : Type) [CommRing R] :
    Nonempty (Reading R (shelf p)) := by
  exact read_proof R (shelf p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet
