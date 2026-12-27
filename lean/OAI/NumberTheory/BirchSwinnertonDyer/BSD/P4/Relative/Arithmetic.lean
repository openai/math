module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BlochSelmer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite

/-!
# Arithmetic data (wrapper after proving finiteness)
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative

open Common Function
theorem arithmetic_data (A : AV ℚ) [A.BlochSetup] {S : Finset Nat.Primes}
    (g : ∀ p ∉ S, A.GoodAt (ratPlace p)) :
    (∀ p, A.IsSelIndex S p (A.selIndex S p)) ∧
    A.perG.det ≠ 0 ∧
    HasFiniteSupport (A.selIndex S) ∧
    ((|A.perG.det| * ∏' p : Nat.Primes, (p : ℝ) ^ A.selIndex S p : ℝ) : ℂ) =
      A.B * A.euler.DS S 0 * (∏ p ∈ S, (1 - (p : ℂ)⁻¹)) ^ A.rank := by
  exact A.punctured_volume_G g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative
