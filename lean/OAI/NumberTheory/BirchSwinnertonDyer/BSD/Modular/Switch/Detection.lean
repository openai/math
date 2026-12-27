module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Two.Localize

/-!
# Detection at Taylor–Wiles elements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common

namespace BSD.Modular.Switch

variable {p : Nat.Primes} (X : Start p)

theorem regular (hp : p.val = 3 ∨ p.val = 5) (m : ℕ) :
    ∃ σ : Gℚ, (p.val : ℤ_[p])^m ∣ (cyc ℚ p σ : ℤ_[p]) - 1 ∧
      (X.r σ).det = 1 ∧ (X.r.tr σ)^2 ≠ 4 := by
  exact Two.regular X hp m

theorem detect (hp : p.val = 3 ∨ p.val = 5) (m : ℕ) (z : Gℚ → Mat (ZMod p))
    (htr : ∀ g, (z g).trace = 0)
    (hz : ∀ g h, z (g*h) = z g + (X.r g).det • (X.r g * z h * X.r (g⁻¹))) :
    (∃ u : Mat (ZMod p), u.trace = 0 ∧
      ∀ g, z g = (X.r g).det • (X.r g * u * X.r (g⁻¹)) - u) ∨
    ∃ σ : Gℚ, (p.val : ℤ_[p])^m ∣ (cyc ℚ p σ : ℤ_[p]) - 1 ∧
      (X.r σ).det = 1 ∧ (X.r.tr σ)^2 ≠ 4 ∧ (X.r σ * z σ).trace ≠ 0 := by
  exact Two.detect X hp m z htr hz

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
