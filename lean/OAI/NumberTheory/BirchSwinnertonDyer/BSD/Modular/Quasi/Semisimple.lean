module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Symbol
public import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Semisimple

/-!
Characteristic-zero semisimplicity on symbols, via the Tile formula
and Petersson semisimplicity. Here we assume divisibility by
T_ℓ−(ℓ+1) for sufficiently many split ℓ.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open Filter Auto

theorem semisimple (K : Level) :
    ∀ᶠ q in cofinite, ∀ x : Raw ℂ, Central x → Fixed K x →
      (∀ N : ℕ, N ≠ 0 → ∃ᶠ r : Nat.Primes in cofinite,
        (r : ℕ) ≡ 1 [MOD N] ∧
        ∃ y : Raw ℂ, Central y ∧ Fixed K y ∧ hecke r y - ((r : ℕ)+1) • y = x) →
      ∀ a : ℂ, hecke q (hecke q x - a • x) = a • (hecke q x - a • x) →
        hecke q x = a • x := by
  exact Tile.semisimple K

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi
