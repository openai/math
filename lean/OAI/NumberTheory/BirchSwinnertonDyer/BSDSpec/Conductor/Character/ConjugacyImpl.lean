module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Hue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.SymbolRat

/-!
# Conjugacy from the modular symbol
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character

open BSD BSD.Common Polynomial

theorem rational_theta_aux {q : Nat.Primes} {n : ℕ} (χ : Character q n) (E : EC ℚ)
    (hg : E.GoodAt (ratPlace q)) :
    ∃ f : Polynomial ℚ, ∀ z : ℂ, z^n = 1 → z ≠ 1 → aeval z f = χ.theta E.spec z := by
  choose f hf using fun u : (ZMod q.val)ˣ =>
    E.symbol_rat (P8.Quintic.Chromatic.slot u.val)
  have c : Coefficients E (fun u => algebraMap ℚ ℂ (f u)) :=
    .of_symbol hf
  exact ⟨_, fun _ hz hz' => c.poly χ hg hz hz'⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character
