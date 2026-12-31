module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.PrimeDefs

/-!
# Local contact term
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Multiplicative TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Deterministic local contact quadratic expression (`transfer:B`). -/
def contact (p : Nat.Primes) (h : G) (f : Profile G) : ℝ :=
  logPrime p * ∑' j : ℕ+,
    ∫ z, scale z * f z * f (z * (ofAdd (logPrime p), h) ^ j.val) ∂kappa G

/-- Average contact under a return law. -/
def contactLaw (p : Nat.Primes) (ν : Measure G) (f : Profile G) : ℝ :=
  ∫ h, contact p h f ∂ν

end OAI.NumberTheory.Langlands.ArithmeticIntersections
