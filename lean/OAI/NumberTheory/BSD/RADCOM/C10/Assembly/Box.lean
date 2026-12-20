module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Basic

/-!
# Tensor box of two terms

At this level only a formal generating operation. In product
realizations evaluates as an actual tensor product (up to
middle-four interchange between coefficient and the base of
the other factor).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Term
variable {s : Kit} {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {P : Pins I} {Q : Pins J} {R : Pins L}
  {X Y : s.N.Ob}

def box (e : PinEmb P R) (f : PinEmb Q R)
    (U : Term s P X) (V : Term s Q Y) : Term s R (X * Y) :=
  (U.lift e).amp Y ⊓ (V.lift f).lamp X

end OAI.NumberTheory.BSD.RADCOM.C10.Term
