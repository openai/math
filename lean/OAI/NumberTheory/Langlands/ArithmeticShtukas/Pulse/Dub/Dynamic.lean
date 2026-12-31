module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Loop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked

/-!
# Line hypotheses for storage
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse


namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}


open _root_.MeasureTheory
variable {Ω : Type} [MeasureSpace Ω]

namespace Loop

variable (L : Loop B Ω)

structure Clean (x m : ℝ) : Prop where
  rat : ∀ᵐ r ∂volume, L.V.Rational (L.line x r)
  height : Mean (fun r => -L.V.rd (L.line x r)) m
  rank : ∀ᵐ r ∂volume, rk (L.line x r) ≤ 1/2

def Heard (ε : ℝ) (r : Ω) (x y : ℝ) (v : FinPlace E) (d : ℝ) :=
  gap ((spec B v).sp 0 d L.V (L.line x r))
    ((spec B v).sp 0 d L.V (L.line y r)) ≤ (pl B v).weight * d * ε

structure Probe (δ x y : ℝ) (v : FinPlace E) (d : ℝ) : Prop where
  ordinary : v.ramIdx ℚ = 1
  split : v.arFrob ℚ = 1
  near : |x + logPrime v.p - y| ≤ δ
  pos : 0 < d
  narrow : d ≤ δ * exp x * logPrime v.p

structure Dynamic (E : GField) : Prop extends L.Ground where
  high : ∀ᶠ y in atTop, L.Clean y (2 * exp y)
  low : ∀ᶠ x in atBot, L.Clean x (2 * L.S)
  echo : ∀ ε > 0, ∃ δ > 0, ∀ᶠ x in atBot, ∀ (r : Ω), ∀ η > 0,
    ∀ᶠ y in atTop, ∀ (s : Finset (FinPlace E)) (d : FinPlace E → ℝ),
      (∀ v ∈ s, Probe δ x y v (d v) ∧
        ¬(L.Heard ε r x y v (d v) ∧ L.Heard ε r y x v (d v))) →
      ∑ v ∈ s, (pl B v).weight * d v ≤ η * exp y

end Loop

def StoreAPI (B : Base) (E : GField) :=
  ∀ {D : Deck B E}, D.Sound → 1024 ≤ D.w → ∀ n : ℕ, D.w = n →
    ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
      {L : Loop B Ω}, L.Dynamic E → ∃ U, L.Vault D U

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
