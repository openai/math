module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraDefs
public import OAI.NumberTheory.Langlands.URep.Class.Invariants

/-!
# Spectral measures in multiplicity normalization

P1 wave:distribution.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open _root_.MeasureTheory
open scoped Real

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Z measure (multiplicity normalization) of a mode. -/
def modeZ (S : Set Nat.Primes) (h : Nat.Primes → Measure G) (ρ : UDual G) : Measure ℝ :=
  ENNReal.ofReal (ρ.dim / (2 * π)) • modeMeasure S h ρ

/-- Z measure of a representation, adding with multiplicities. -/
def repZ (S : Set Nat.Primes) (h : Nat.Primes → Measure G) (X : URep G) : Measure ℝ :=
  Measure.sum fun ρ => X.cl.mult ρ • modeZ S h ρ

/-- Spectral side of the wave formula. The fixed dimension is written as
`dim Hom(1,X)`. -/
def repWave (S : Set Nat.Primes) (h : Nat.Primes → Measure G) (X : URep G) (f : ℝ → ℂ) : ℂ :=
  (1 : FRep ℂ G).homDim X.rep * pole f - ∫ t, angFT f t ∂repZ S h X

end OAI.NumberTheory.Langlands.ArithmeticIntersections
