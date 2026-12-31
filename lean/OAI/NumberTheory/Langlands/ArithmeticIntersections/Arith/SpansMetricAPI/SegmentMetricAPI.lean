module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment

/-! # Metric tests on spanning forms -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class SpansMetricAPI : Prop where
  coherent {R : Arith} [LengthComplete R.G] (p : ∀ X : R.G, Form X → Prop) :
    Form.Spans p →
    (∀ X L, p X L → ∃ c : ℝ, ∀ U, L.d U ≤ c) →
    (∀ X L, p X L → UpperSemicontinuous L.d) →
    Coherent R
  dense {R : Arith} (p : ∀ X : R.G, Form X → Prop) :
    Form.Spans p →
    (∀ X L, p X L → Dense {U | L.d U ≠ ⊥}) →
    IsDense R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
