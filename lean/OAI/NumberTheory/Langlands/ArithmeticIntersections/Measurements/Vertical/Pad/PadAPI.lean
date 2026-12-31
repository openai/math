module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad

/-! Pricing and taxation of independent pads. -/

@[expose] public section
noncomputable section

open Filter
open scoped NNRat

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace Vertical.Pad

open Oscillator

variable {p : ℕ} [Fact p.Prime] {N : Type} (c : LocalScene p N)

/-- Standalone price of a single-oscillator centered pad. -/
def oneCost (o : Var) (r : Port) (t b : ℝ) : ℝ :=
  (bill c ⟨Osc.single o r (0 : Signal p Unit),
    full c.frame (0,t) (fun _ ↦ .X o) b⟩ .one).price.toReal

class LawAt : Prop where
  bounded {J L : Type} [Finite J] [Finite L] (P : Pad J) (hp : P.Good)
      (bg : Probe c.D.data L) (K : Kit c.s p N L) (hk : K.Good) (hf : P.Fresh K) :
    Bounded c bg K (P.over c K) (P.cost c) (P.cost c)

  cost_sum {J : Type} [Finite J] (P : Pad J) (hp : P.Good) :
    P.cost c = ∑ᶠ j, oneCost c (P.name j) (P.port j) P.time (P.center j)

  /-- Exact mixed-degree price comparison. On the right are the original
  intercepts, on the left the shifted ones. `x` can have either sign. -/
  tax_le {J L : Type} [Finite J] [Finite L] (P : Pad J) (hp : P.Good)
      (K : Kit c.s p N L) (hk : K.Good) (hf : P.Fresh K) (x : ℝ)
      {S S' : Set (Offer c.s p N L)} (hS : (P.over c K).Legal S)
      (hS' : ((P.tax x).over c K).Legal S')
      (h : ∀ a ∈ S', ∃ b, {a with score := b} ∈ S ∧ P.Rescore c x a b)
      {T : Stamp c.s p N L} (hT : T.Legal K.osc) :
    bill c (((P.tax x).over c K).add S') T ≤ bill c ((P.over c K).add S) T

class Law : Prop where
  atScene {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N] (c : LocalScene p N) : LawAt c

attribute [instance] Law.atScene

end Vertical.Pad

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
