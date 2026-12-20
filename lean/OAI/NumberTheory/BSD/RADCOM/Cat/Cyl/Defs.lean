module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

/-- Sum of two cylinders; dual operation to the rectangle `U * V`. Synonym for `Ob.cross`; prefer `X.cross Y U V`. -/
abbrev cyl (C : Sheet) [C.Tensor] [C.Rectangle] (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  X.cross Y U V

end OAI.NumberTheory.BSD.RADCOM.Sheet
