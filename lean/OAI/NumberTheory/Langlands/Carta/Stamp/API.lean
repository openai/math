module

public import OAI.NumberTheory.Langlands.Carta.Stamp.Book
public import OAI.NumberTheory.Langlands.Params
public import OAI.NumberTheory.Langlands.Param.FiniteDefs

/-!
# Stamp bridge target
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Carta.Stamp

set_option autoImplicit false

/-- Any local realization of the finite local component of a unitary cusp
gets a stamp: the Weil trace for the Paper 6 local parameter. -/
def Ready : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (P : UCusp F n) (v : FinPlace F) (π : HilbRep (MGL n v.Comp)),
    π.IsIso (P.loc v).rep →
      ∃ b : Book v.Comp, b.Issued π (P.params.finite v).weilPart.char

/-- Existence irrespective of the use in cuspidal parameters. -/
def Available : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K],
    ∃ b : Book K, b.Sealed ∧
      ∀ {n : ℕ}, 0 < n → ∀ (π : SmRep (MGL n K)), Generic π →
        b.ink π = (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.localRec (BZ.Irr.ofRep π)).weilPart.char

end OAI.NumberTheory.Langlands.Carta.Stamp
