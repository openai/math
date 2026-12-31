module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.Weights
public import OAI.NumberTheory.Langlands.PeriodOps
public import OAI.NumberTheory.Langlands.FRep.H0

/-!
# No local invariants in negative weights (interface)
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticGeometry.Langlands

class LocalZero [PeriodRings] : Prop where
  neg
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}
    (hX : X.Geometric) (hw : X.WeightsIn ι (Set.Iio 0)) (v : FinPlace F) :
    (X.loc v).h0 = 0 ∧ ∀ h, (X.loc v).DCrisFixed (pGal v.Comp p h) = ⊥

namespace LocalZero

variable [PeriodRings] [LocalZero] {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {w : ℤ}

theorem h0_zero (hX : X.Geometric) (hw : X.HasWeight ι w) (neg : w < 0)
    (v : FinPlace F) : (X.loc v).h0 = 0 :=
  (LocalZero.neg hX (hw.weightsIn neg) v).1

theorem fixed_bot (hX : X.Geometric) (hw : X.HasWeight ι w) (neg : w < 0)
    (v : FinPlace F) (h) : (X.loc v).DCrisFixed (pGal v.Comp p h) = ⊥ :=
  (LocalZero.neg hX (hw.weightsIn neg) v).2 h

end LocalZero
end OAI.NumberTheory.Langlands.BlochKato
