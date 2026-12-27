module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Dictionary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.H.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Accessor

/-!
# Galois compatibility in the Kummer dictionary
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

variable {p : Nat.Primes} {t : Packet p} {U : Level} {m : ℕ}

namespace Matches

variable {x : H t} {y : Kummer m U}
variable (h : Matches x y) (hm : Power p m) (hU : Marked U)

include h hm hU

theorem gal (σ : ℂ ≃+* ℂ) : Matches (autRat σ • x) (σ • y) := by
  rw [← H.gal_apply, gal_eq]; exact Absolute.matchesAction hm hU h σ

theorem galAt {q : Nat.Primes} (σ : Gq q) : Matches (loc q σ • x) (σ • y) := by
  rw [← autRat_atGal]
  exact h.gal hm hU _

theorem gal_fixed (σ : ℂ ≃+* ℂ) :
    σ • y = y ↔ autRat σ • x = x :=
  ((h.gal hm hU σ).iff_eq h hm).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Matches
