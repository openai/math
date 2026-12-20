module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs

/-!
# Pointwise operations on diagrams

`sub` and `quot` meaningful on stable cuts. `conj` transport along isos.
Tensor `X.right A`, `X.left A` with a constant diagram on right resp. left.
`F.table` apply a functor pointwise.

All operations use literal pointwise formulas, including for invalid
diagrams. Thus, e.g., `X.right A` makes sense even if X is only
asymptotically valid in some family.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C D : Sheet} {N : Net}

namespace Table
variable (X : C.Table N) (U : N.V → C.Cut)

section
variable [C.Reg]

def sub : C.Table N where
  obj i := (X.obj i).sub (U i)
  arr e := (X.arr e).subMap (U (N.src e)) (U (N.tgt e))

@[simp] theorem obj_sub (i) : (X.sub U).obj i = (X.obj i).sub (U i) := rfl
@[simp] theorem arr_sub (e) :
    (X.sub U).arr e = (X.arr e).subMap (U (N.src e)) (U (N.tgt e)) := rfl

def incl (i : N.V) : C.Arr := (X.obj i).incl (U i)

@[simp] theorem incl_apply (i) : X.incl U i = (X.obj i).incl (U i) := rfl

end

section
variable [C.Coker]

def quot : C.Table N where
  obj i := (X.obj i).quot (U i)
  arr e := (X.arr e).quotMap (U (N.src e)) (U (N.tgt e))

@[simp] theorem obj_quot (i) : (X.quot U).obj i = (X.obj i).quot (U i) := rfl
@[simp] theorem arr_quot (e) :
    (X.quot U).arr e = (X.arr e).quotMap (U (N.src e)) (U (N.tgt e)) := rfl

def proj (i : N.V) : C.Arr := (X.obj i).proj (U i)

@[simp] theorem proj_apply (i) : X.proj U i = (X.obj i).proj (U i) := rfl

end

variable (f : N.V → C.Arr)

def conj : C.Table N where
  obj i := (f i).tgt
  arr e := f (N.tgt e) ⊚ X.arr e ⊚ (f (N.src e)).inv

@[simp] theorem obj_conj (i) : (X.conj f).obj i = (f i).tgt := rfl
@[simp] theorem arr_conj (e) :
    (X.conj f).arr e = f (N.tgt e) ⊚ X.arr e ⊚ (f (N.src e)).inv := rfl

section
variable [C.Tensor] (A : C.Ob)

def right : C.Table N where
  obj i := X.obj i * A
  arr e := X.arr e * A.id

@[simp] theorem obj_right (i) : (X.right A).obj i = X.obj i * A := rfl
@[simp] theorem arr_right (e) : (X.right A).arr e = X.arr e * A.id := rfl

def left : C.Table N where
  obj i := A * X.obj i
  arr e := A.id * X.arr e

@[simp] theorem obj_left (i) : (X.left A).obj i = A * X.obj i := rfl
@[simp] theorem arr_left (e) : (X.left A).arr e = A.id * X.arr e := rfl

end
end Table

namespace Map
variable (F : C.Map D) (X : C.Table N)

def table : D.Table N where
  obj i := F.ob (X.obj i)
  arr e := F.arr (X.arr e)

@[simp] theorem obj_table (i) : (F.table X).obj i = F.ob (X.obj i) := rfl
@[simp] theorem arr_table (e) : (F.table X).arr e = F.arr (X.arr e) := rfl

end Map
end OAI.NumberTheory.BSD.RADCOM.Sheet
