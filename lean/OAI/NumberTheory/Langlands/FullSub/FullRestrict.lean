module

public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub

/-!
# Restriction of a tensor functor
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FullSub

open scoped Ac

variable {C D : Ac} [Tensor C] [Tensor D] (P : FullSub C) [P.MulClosed] [P.UnitClosed]

/-- Like `P.inclT.seq F` but multiplication and unit constraints definitionally
those of `F`. -/
def restrictT (F : TFun C D) : TFun P.cat D where
  toAF := P.incl.seq F.toAF
  mul X Y := F.mul X.1 Y.1
  mul_nat f g := F.mul_nat (P.incl.map f) (P.incl.map g)
  assoc X Y Z := F.assoc X.1 Y.1 Z.1
  braid X Y := F.braid X.1 Y.1
  unit := F.unit
  lunit X := F.lunit X.1
  runit X := F.runit X.1

end OAI.NumberTheory.Langlands.FullSub
