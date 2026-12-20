module

public import OAI.NumberTheory.BSD.C06.LexCut.Red
public import OAI.NumberTheory.BSD.C12.BLex.Linear
public import OAI.NumberTheory.BSD.Central.Point.KLin
import OAI.NumberTheory.BSD.C06.Lex.LaxBasic

/-! # Linearity of the functor at a specialization point -/

public section

namespace OAI.NumberTheory.BSD.BLex

variable {S : LexChart} {A : AC} [A.Tensor] {F : BLex S A}
  {K : Type} [CommRing K] [AG.Over K S.X] {k : A.KLin K}

theorem IsLinear.red (h : F.IsLinear k) (P : A.Point) :
    (F.red P).IsLinear (P.pushKLin k).toScalars :=
  h.over.lexify (P.linear_pushKLin k)

end OAI.NumberTheory.BSD.BLex
