module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Over
public import OAI.NumberTheory.Langlands.Ac.Size

/-!
# Restricting an arithmetic via the envelope

Over a generic system realized in an arithmetic R, generate an arithmetic by
chosen forms in R.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Cardinal
open scoped Ac

variable {R : Arith} {g : Gen}

/-- Operations on generating forms in R. -/
structure ClosedOps (F : TFun g.G R.G) (p : ∀ X, Form (F X) → Prop) : Prop where
  zero : p 0 ((0 : R.Bundle).form.reframe F.zeroIso.symm)
  unit : p _ (R.unit.form.reframe F.unit)
  bip : ∀ ⦃X Y L M⦄, p X L → p Y M → p _ ((L.bip M).reframe (F.bipIso X Y).symm)
  tensor : ∀ ⦃X Y L M⦄, p X L → p Y M → p _ ((L.tensor M).reframe (F.mul X Y))

/-- Arithmetic restriction to forms satisfying p, allowing saturated intervals. -/
structure Restriction (F : TFun g.G R.G) (p : ∀ X, Form (F X) → Prop) where
  over : g.Over
  hom : MapOver over.toArith R F
  d_eq {X} (L : Form (R := over.toArith) X) (U : Sb X) :
    (hom.map.form L).d (F.sub U) = L.d U
  hits : ∀ X M, p X M → ∃ L, hom.map.form L = M
  spans : Form.Spans (R := over.toArith) (fun X L => p X (hom.map.form L))

class RestrictAPI : Prop where
  restrict {R : Arith} (g : Gen) (F : TFun g.G R.G) (p : ∀ X, Form (F X) → Prop) :
    F.toAF.Exact → (∀ X, R.rank (F X) = g.rank X) → ClosedOps F p →
    ∃ T : Restriction F p, ∀ κ, ℵ₀ ≤ κ → g.G.SizeLE κ →
      (∀ X, #{ M // p X M } ≤ κ) → T.over.toArith.C.SizeLE κ

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
