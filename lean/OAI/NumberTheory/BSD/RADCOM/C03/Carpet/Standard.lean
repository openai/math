module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Defs

/-!
# Hypotheses for realization of degrees

In addition to rectangle and block rules, require structural wires to
have graph of degree (at least) degree of the source. This phrasing is
convenient in passage to the enlargement, where degree might increase.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

namespace Studio
variable (S : Studio)

def flip (A B) : S.Hom (S.plus A B) (S.plus B A) :=
  S.copair (S.inr B A) (S.inl B A)

def plusAssoc (A B C) : S.Hom (S.plus (S.plus A B) C) (S.plus A (S.plus B C)) :=
  S.copair
    (S.copair (S.inl _ _) (S.comp (S.inr _ _) (S.inl _ _)))
    (S.comp (S.inr _ _) (S.inr _ _))

def tailFlip (A B C) : S.Hom (S.plus A (S.plus B C)) (S.plus A (S.plus C B)) :=
  S.plusMap (S.id A) (S.flip B C)

def disLeft (A B C) : S.Hom (S.plus (A * B) (A * C)) (A * S.plus B C) :=
  S.copair (S.whisker A (S.inl B C)) (S.whisker A (S.inr B C))

def disRight (A B C) : S.Hom (S.plus (A * C) (B * C)) (S.plus A B * C) :=
  S.copair (S.tensor (S.inl A B) (S.id C)) (S.tensor (S.inr A B) (S.id C))

end Studio

namespace Carpet

variable {S : Studio} (P : Carpet S)

/-- Test integral wires on the degree of their graphs. -/
structure Integral {A B} (f : S.Hom A B) : Prop where
  reg : P.Reg (P.graph f)
  le : P.total A ≤ P.deg (P.graph f)

structure Standard : Prop where
  id (A) : P.Integral (S.id A)
  flip (A B) : P.Integral (S.flip A B)
  plusAssoc (A B C) : P.Integral (S.plusAssoc A B C)
  tailFlip (A B C) : P.Integral (S.tailFlip A B C)
  braid (A B) : P.Integral (S.braid A B)
  disLeft (A B C) : P.Integral (S.disLeft A B C)
  disRight (A B C) : P.Integral (S.disRight A B C)

/-- Input for realization by bundles. For obtaining full Core (tilted
tensor compatibility), also have `P.Upper`. -/
structure Ready : Prop extends P.Pure, P.Grid, P.Standard where
  split (A B) : P.Split (S.inl A B) (S.inr A B)
  dense (A) : Dense {x : P.Cut A | P.Reg x}

end Carpet

end OAI.NumberTheory.BSD.RADCOM
