module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR

/-- Rectangle lengths are multiplicative on fibers. -/
class ProductLength (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] : Prop where
  len_one : len (1 : C.Cut) = 1
  len_mul {X Y : C.Ob} {U V : C.Cut} :
    U ≤ X.full → V ≤ Y.full → len (U * V) = len U * len V

end OAI.NumberTheory.BSD.RADCOM.Sheet
