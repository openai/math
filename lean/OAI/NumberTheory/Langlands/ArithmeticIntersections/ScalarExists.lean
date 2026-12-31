module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignedSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureEarly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarChange
import OAI.NumberTheory.Langlands.PrimeSummable

/-! P8 supplier: zeta spectrum for all finite omissions.
Take any first spectrum and change omission set.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

theorem scalar_exists (S : Set Nat.Primes) (h : S.Finite) : ∃ M, ScalarSpectrum S M := by
  have p := First.spectrum ⊥
  exact ⟨_, p.scalar.change p.sparse (isSparse_of_finite h)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
