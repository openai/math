module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Braced
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Steam.Farey

/-!
# The matrix and weighted additive systems
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch
open Nat (Primes)
open Brand Filter
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {p : Primes} {τ : Branch p} {y : E.cofShape → ℤ} {h : Γ}

theorem exists_portfolio (hy : E.Vane (sign τ) y) (hh : E.axle p h ≠ 0) :
    ∃ b α M, E.Portfolio τ y h b α M := by
  exact Steam.exists_portfolio hy hh

theorem eventually_portfolio (E : EC ℚ) :
    ∀ᶠ p in cofinite, ∀ (τ : Branch p) y h,
      E.Vane (sign τ) y → IsUnit (E.axle p h) →
        ∃ b, IsUnit b ∧ ∃ α M, E.Portfolio τ y h b α M := by
  exact Steam.eventually_portfolio E

theorem substantial (hy : E.Vane (sign τ) y) (hh : E.axle p h ≠ 0) :
    ∃ d z, d ≠ 0 ∧ E.Bonded τ y h d z := by
  obtain ⟨_, _, _, g⟩ := exists_portfolio hy hh
  exact ⟨_, _, mul_ne_zero g.toBacker.alpha_ne
    ((map_ne_zero_iff _ PowerSeries.C_injective).mpr g.ne), g.matrix⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
