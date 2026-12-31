module

public import OAI.NumberTheory.Langlands.FRep.Unramified
public import OAI.NumberTheory.Langlands.FRep.GeoLoc
public import OAI.NumberTheory.Langlands.QpBar

/-!
# Finite ramification and good places
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open Filter

variable {F : Type} [Field F] [NumberField F] {k : Type} [Field k]
  {p : ℕ} [Fact p.Prime]

/-- Unramified restriction. -/
def UnramifiedAt (X : FRep k (AbsGal F)) (v : FinPlace F) : Prop :=
  (X.loc v).Unramified

/-- Unramified outside a finite set of places. -/
def FinitelyRamified (X : FRep k (AbsGal F)) : Prop :=
  ∀ᶠ v in cofinite, X.UnramifiedAt v

/-- Good place: not over p, and unramified. -/
def Good (X : FRep (QpBar p) (AbsGal F)) (v : FinPlace F) : Prop :=
  v.p.val ≠ p ∧ X.UnramifiedAt v

end OAI.NumberTheory.Langlands.FRep
