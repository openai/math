module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KFloor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Generators
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Key.Intersection

/-!
# Kummer image for F₁

The Kummer translation of the distinguished rational point is onto
at every prime power, even for p = 2.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common BSD.P6.Three89 Function

namespace BSD.P8.Key

theorem full_R (p : Nat.Primes) (k : ℕ) :
    Surjective (fun σ => F1.translation (p.val ^ k) σ (Modn.mk (p.val ^ k) R)) := by
  exact all_levels p k

end BSD.P8.Key

end OAI.NumberTheory.BirchSwinnertonDyer
