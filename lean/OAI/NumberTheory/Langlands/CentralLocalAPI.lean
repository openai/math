module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.Weights
public import OAI.NumberTheory.Langlands.SelmerGlobal

/-!
# Central algebraic normalization interface

Geometric extensions are exactly the finite Selmer classes in weight −1.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

class BlochKato.CentralLocal [PeriodRings] : Prop where
  local_central
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}
    (hX : X.Geometric) (hw : X.HasWeight ι (-1))
    (v : FinPlace F) :
    (X.loc v).localCondition p .e = (X.loc v).localCondition p .g
  geomExt_eq_selmer
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}
    (hX : X.Geometric) (hw : X.HasWeight ι (-1)) :
    X.geomExt = X.selmer ∅

namespace FRep.Geometric
export BlochKato.CentralLocal (local_central geomExt_eq_selmer)
end FRep.Geometric
end OAI.NumberTheory.Langlands
