module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet}

/-- Quotient rank for cut in X. -/
def Ob.codim [C.Length] (X : C.Ob) (U : C.Cut) : ℝ := X.rk - OAI.NumberTheory.HeckeWeil.AR.len U

/-- Quotient charge for cut in X. -/
def Charge.codim (q : C.Charge) (X : C.Ob) (U : C.Cut) : ℝ := q.obj X - q U

/-- Cut defining the tensor product quotient of `X * Y`. -/
def Ob.qprod [C.Tensor] [C.Rectangle]
    (X : C.Ob) (U : C.Cut) (Y : C.Ob) (V : C.Cut) : C.Cut :=
  U * Y.full ⊔ X.full * V

end OAI.NumberTheory.BSD.RADCOM.Sheet
