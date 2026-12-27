module

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Field calculation interface for the 5-descent

`Octic.line` says that the Kummer classes satisfying the Galois eigenvalue
and valuation conditions are all powers of a single class modulo fifth powers
in the degree-eight field. For the construction, see `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five.existsOctic`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five

open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

/-- The eigenclass calculation in the octic field L:
at most a line of candidate classes. -/
structure Octic (L : Type) [Field L] [NumberField L] where
  degree : Module.finrank ℚ L = 8
  i : L
  t : L
  τ : Gal(L/ℚ)
  sq : i^2 = -1
  fourth : t^4 = 5 + 10*i
  map_i : τ i = i
  map_t : τ t = i*t
  line : ∃ x : L, x ≠ 0 ∧
    ∀ y : L, y ≠ 0 → (∃ z : L, τ y = y^2 * z^5) →
      (∀ v : HeightOneSpectrum (𝓞 L), (10 : 𝓞 L) ∉ v.asIdeal →
        5 ∣ count L v (spanSingleton (𝓞 L)⁰ y)) →
      ∃ (n : ℕ) (z : L), y = x^n * z^5

/-- Statement that the octic calculation delivers. -/
def ExistsOctic : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (Octic L)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five
