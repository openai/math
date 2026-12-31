module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment
public import OAI.NumberTheory.Langlands.Ac.Size

/-!
# The arithmetic envelope (API)

Paper 1, Prop. `amb:envelope`, algebraic part. Map lifting is separate
(`Lift`), as are consequences for metric properties.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Cardinal

variable {g : Gen}

/-- An arithmetic envelope realizing the given symbol system. -/
structure Envelope (P : ProtoTensor g) where
  over : g.Over
  form {X} : P.Sym X → Form (R := over.toArith) X
  form_nil : form P.nil = (0 : over.toArith.Bundle).form
  form_unit : form P.unit = over.toArith.unit.form
  form_plus {X Y} (x : P.Sym X) (y : P.Sym Y) :
    form (P.plus x y) = (form x).bip (form y)
  form_tensor {X Y} (x : P.Sym X) (y : P.Sym Y) :
    form (P.tensor x y) = (form x).tensor (form y)
  d_eq {X} (x : P.Sym X) (U : Sb X) : (form x).d U = P.d x U
  interval {Y} (M : Form (R := over.toArith) Y) :
    ∃ (X : g.G) (x : P.Sym X), (form x).Interval M

abbrev Envelope.R {P : ProtoTensor g} (E : Envelope P) : Arith :=
  E.over.toArith

/-- Arithmetic envelope theorem (algebraic part). -/
class EnvelopeAPI : Prop where
  exists_envelope {g : Gen} (P : ProtoTensor g) :
    ∃ E : Envelope P, ∀ κ, ℵ₀ ≤ κ → g.G.SizeLE κ →
      (∀ X, #(P.Sym X) ≤ κ) → E.R.C.SizeLE κ

/-- A choice of arithmetic envelope. -/
def ProtoTensor.envelope [EnvelopeAPI] (P : ProtoTensor g) : Envelope P :=
  (EnvelopeAPI.exists_envelope P).choose

theorem ProtoTensor.sizeLE_envelope [EnvelopeAPI] (P : ProtoTensor g)
    (κ : Cardinal) (hκ : ℵ₀ ≤ κ) (hg : g.G.SizeLE κ) (hs : ∀ X, #(P.Sym X) ≤ κ) :
    P.envelope.R.C.SizeLE κ :=
  (EnvelopeAPI.exists_envelope P).choose_spec κ hκ hg hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
