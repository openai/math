module

public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub

/-! # Restricting tensor functor domain to full subcategory -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FullSub

open scoped Ac

variable {C D : Ac} (P : FullSub C)

section
variable [SemTensor C] [SemTensor D] [P.MulClosed]

/-- Restriction to full subcategory. Same tensor comparison data by definition. -/
@[instance_reducible]
def preST (F : STFun C D) : STFun P.cat D where
  toAF := P.incl.seq F.toAF
  mul X Y := F.mul X.1 Y.1
  mul_nat f g := F.mul_nat (P.incl.map f) (P.incl.map g)
  assoc X Y Z := F.assoc X.1 Y.1 Z.1
  braid X Y := F.braid X.1 Y.1

end

variable [Tensor C] [Tensor D] [P.MulClosed] [P.UnitClosed]

@[instance_reducible]
def preT (F : TFun C D) : TFun P.cat D where
  toSTFun := P.preST F.toSTFun
  unit := F.unit
  lunit X := F.lunit X.1
  runit X := F.runit X.1

end OAI.NumberTheory.Langlands.FullSub
