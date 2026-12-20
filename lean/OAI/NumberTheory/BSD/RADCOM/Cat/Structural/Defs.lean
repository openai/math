module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs

/-! Structural arrows for biproducts and tensor distributivity. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

variable {C : Sheet}

def plusSwap (X Y : C.Ob) : C.Arr :=
  (X.snd Y).pair (X.fst Y)

def plusAssoc (X Y Z : C.Ob) : C.Arr :=
  (X.fst Y ⊚ (X ⊞ Y).fst Z).pair
    ((X.snd Y ⊚ (X ⊞ Y).fst Z).pair ((X ⊞ Y).snd Z))

variable [C.Tensor]

def plusMul (X Y Z : C.Ob) : C.Arr :=
  (X.fst Y * Z.id).pair (X.snd Y * Z.id)

def mulPlus (X Y Z : C.Ob) : C.Arr :=
  (X.id * Y.fst Z).pair (X.id * Y.snd Z)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
