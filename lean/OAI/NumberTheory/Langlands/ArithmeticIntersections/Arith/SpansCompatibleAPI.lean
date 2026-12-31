module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment
public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.DegreeTensorDefs

/-!
# Testing convolution on spanning forms

Paper 1 arithmetic. Closure `.SpansCompatibleClosure`, `spansCompatibleAPI`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace Form

variable {R : Arith} [Coherent R] {X Y : R.G}

def degree (L : Form X) : Degree (Sb X) := L.rep.degree

@[simp] theorem degree_apply (L : Form X) (U : Sb X) : L.degree U = L.d U := rfl

/-- Reverse grid criterion. -/
abbrev Reverse (L : Form X) (M : Form Y) : Prop :=
  (Sb.pair X Y).Reverse L.degree M.degree (L.tensor M).degree

end Form

/-- The untilted slope convolution follows if the reverse criterion holds on generators. -/
class SpansCompatibleAPI : Prop where
  compatible {R : Arith} [Coherent R] (p : ∀ X : R.G, Form X → Prop) :
    Form.Spans p →
    (∀ X Y L M, p X L → p Y M → L.Reverse M) →
    Compatible R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
