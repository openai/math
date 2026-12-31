module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PackingDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResidualDefs
public import OAI.NumberTheory.Langlands.IsSparse.SparseDefs
public import OAI.NumberTheory.Langlands.UnitDefs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Signed-measure and scalar spectrum theorems

API used by the modes argument; see P1 scalar:spectrum, modes:signed, modes:pulse.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory

/-- Scalar spectrum conclusions. The logarithmic unit-interval bound together
with the separate one for `scalarResidual` majorize total variation in the signed
assertion of scalar:spectrum. -/
structure ScalarSpectrum (S : Set Nat.Primes) (M : Measure ℝ) : Prop where
  represents : RepresentsKernel S 1 1 M (scalarResidual S)
  growth : HasUnitBound M (fun t => Real.log (2 + |t|))
  zeros : ∀ t ∈ M.support, riemannZeta (1 / 2 + Complex.I * t) = 0
  gap : 0 ∉ M.support
  discrete : IsDiscrete M.support

/-- Construction from packing inequalities. -/
class SignedTheory : Prop where
  /-- Scalar theorem. Either packing hypothesis suffices by itself. -/
  scalar {S : Set Nat.Primes} : IsSparse S →
    ((∀ u, 0 < u → ScalarPacked S (1 / 2) u) ∨ (∃ u > 0, ScalarPacked S 1 u)) →
    ∃ M : Measure ℝ, ScalarSpectrum S M
  /-- General mode. The signed measure is given as the difference of a positive measure
  and a nonnegative quadratic density. Thus all atoms are nonnegative and the total
  variation has a quadratic unit interval bound. -/
  signed {S : Set Nat.Primes} {a : ℝ} {b : Nat.Primes × ℕ+ → ℂ} {u : ℝ} :
    IsSparse S → (∀ m, m.1 ∉ S → ‖b m‖ ≤ 1) → 0 < u →
    ScalarPacked S 1 u → MixedPacked S a b 1 u →
    ∃ (μ : Measure ℝ) (C : ℝ), 0 ≤ C ∧
      RepresentsKernel S a b μ (fun t => C * (1 + t^2)) ∧
      HasUnitBound μ (fun t => (1 + |t|)^2)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
