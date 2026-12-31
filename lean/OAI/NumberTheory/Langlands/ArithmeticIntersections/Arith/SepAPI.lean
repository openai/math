module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Sep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Limit

@[expose] public section
noncomputable section

/-! Separation transfers exactly (including thresholds). -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class SeparationTransport : Prop where
  along {R S : Arith} [Coherent R] [Coherent S] {D} {m : Map R S}
    (h : R.SeparatesAbove D) (hm : m.Strong) : S.SeparatesAbove D
  scale {R : Arith} [Coherent R] {D}
    (h : R.SeparatesAbove D) (c : {x : ℝ // 0 < x}) : (R.scale c).SeparatesAbove D
  reversal {R S : Arith} [Coherent R] [Coherent S] {D}
    (h : R.SeparatesAbove D) (r : Reversal R S) : S.SeparatesAbove D
  pass {I : Type} {U : UFrame I} [U.CI] {R : I → Arith} {S D}
    (p : Passage U R S) (h : ∀ i, (R i).SeparatesAbove D) : S.SeparatesAbove D

namespace SeparatesAbove
export SeparationTransport (along scale reversal)
end SeparatesAbove

theorem Passage.separatesAbove [SeparationTransport] {I : Type} {U : UFrame I} [U.CI]
    {R : I → Arith} {S D} (p : Passage U R S) (h : ∀ i, (R i).SeparatesAbove D) :
    S.SeparatesAbove D :=
  SeparationTransport.pass p h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
