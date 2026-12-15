/-
This formalization uses Lean and the work of the mathlib Community,
“The Lean Mathematical Library” (CPP 2020), https://doi.org/10.1145/3372885.3373824.
The original computations used Python, NumPy and SymPy. Lean checks the finite computations here.
-/
import OAI.NumberTheory.Beal.Signatures
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
import OAI.NumberTheory.Beal.Cyclic.DegreeTwelveEstimate
import OAI.NumberTheory.Beal.Cyclic.Rational
import OAI.NumberTheory.Beal.Pair
import OAI.NumberTheory.Beal.TwoCubes.Main
import OAI.NumberTheory.Beal.Edwards.Main
import OAI.NumberTheory.Beal.Mordell.Signature34
import OAI.NumberTheory.Beal.Klein.Signature347

/-!
# Beal's conjecture

The spectral inequality bounds primitive sums. The signature split combines
these bounds with descent and finite exclusions for the small exponents.
-/

namespace OAI.NumberTheory.Beal

open Cyclic

/-- Every positive solution with all three exponents at least three has a common prime. -/
theorem conjecture :
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    3 ≤ x → 3 ≤ y → 3 ≤ z →
    a ^ x + b ^ y = c ^ z →
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  have height := global_of_spectral @Spectral.inequality localBridge
  have rationalHeightBound := rationalBounds height
  have degreeSixBound := degreeSix_of_global height
  have degreeTwelveBound := Cyclic.degreeTwelve_of_global height
  exact conjecture_of_signature_families
    (Pair.exclude rationalHeightBound degreeSixBound degreeTwelveBound)
    (exclude33k height)
    (Edwards.exclude345 degreeSixBound degreeTwelveBound)
    (Mordell.exclude34 rationalHeightBound degreeSixBound degreeTwelveBound Klein.finite347)

end OAI.NumberTheory.Beal
