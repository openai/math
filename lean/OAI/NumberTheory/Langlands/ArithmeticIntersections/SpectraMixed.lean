module

public import Mathlib.Data.EReal.Operations
public import OAI.NumberTheory.Langlands.PrimeDefs
public import OAI.Analysis.Langlands.IsSignal.SignalBasic
public import OAI.NumberTheory.Langlands.TimeGroup.Measure

/-!
# Mixed energy inequality (interface)

Paper 1 Part 2 / Part 3 interface (Theorem `transfer:mixed`).
-/

@[expose] public section

noncomputable section

open Multiplicative MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

/-- The mixed inequality, parametrized by a cross term (twice the symmetric pairing `P`). -/
def HasMixed {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
    (E : (X → ℝ) → ℝ≥0∞) (cross : (X → ℝ) → (X → ℝ) → ℝ) : Prop :=
  ∀ ⦃W U V : X → ℝ⦄, IsSignal W → IsSignal U → IsSignal V → 0 ≤ W → 0 ≤ U → 0 ≤ V →
    (∀ᵐ x ∂μ, U x * V x = 0) →
    (E (W + U + V) : EReal) + E W ≤ E (W + U) + (E (W + V) : EReal) + cross U V

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [CompactSpace G] [BorelSpace G] [IsTopologicalGroup G]

/-- Forward (unsymmetrized) raw mixed cross term. This includes the pole product.
`S` is the omitted set and `h p` is the law of the return label at p. -/
def rawForward (S : Set Nat.Primes) (h : Nat.Primes → Measure G) (U V : TimeGroup G → ℝ) : ℝ :=
  (∫ z, U z * Real.exp (-z.1.toAdd / 2) ∂kappa G) *
    (∫ z, V z * Real.exp (z.1.toAdd / 2) ∂kappa G)
  - ∑' q : Nat.Primes × ℕ+,
      (Sᶜ.indicator (fun _ => primeWeight q) q.1) *
      ∫ z, U z * (∫ g, V (z * (ofAdd (primeTime q), g ^ q.2.val)) ∂h q.1) ∂kappa G

/-- Symmetric raw cross term (`2P_raw(U,V)`). -/
def rawCross (S : Set Nat.Primes) (h : Nat.Primes → Measure G) (U V : TimeGroup G → ℝ) : ℝ :=
  rawForward S h U V + rawForward S h V U

/-- Interval energy finiteness (`transfer:cap`). -/
def HasEnergyCap (E : (TimeGroup G → ℝ) → ℝ≥0∞) : Prop :=
  ∀ u : ℝ, 0 < u →
    E (fun z => (Set.Icc 0 u).indicator (fun x => Real.exp (x / 2)) z.1.toAdd) < ⊤

end OAI.NumberTheory.Langlands.ArithmeticIntersections
