module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Shape
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs

/-!
# Grid operations

Applying a functor or tensoring with an object, subobjects, quotient objects,
and direct sums. See `Defs` for reindexing, `UL` for ultralimits.
This file includes basic unfolding lemmas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet

/-- Block diagonal of a family of arrows. -/
def Sheet.StackShape.block {C : Sheet} {ι : Type*} [Finite ι]
    (s : C.StackShape ι) (f : ι → C.Arr) : C.Arr :=
  (s.make (fun i => (f i).src)).diag (s.make (fun i => (f i).tgt)) f

namespace C05

variable {T : Tower} {C D : Sheet}

namespace Grid

variable (W : Grid T C)

/-- Apply a functor. -/
def map (φ : C.Map D) : Grid T D :=
  make (fun F A => φ.ob (W.X F A)) (fun e => φ.arr (W.arrow e))

def tensorLeft [C.Tensor] (X : C.Ob) : Grid T C :=
  make (fun F A => X * W.X F A) (fun e => X.id * W.arrow e)

def tensorRight [C.Tensor] (X : C.Ob) : Grid T C :=
  make (fun F A => W.X F A * X) (fun e => W.arrow e * X.id)

def sub [C.Reg] (U : Face → HMat ℕ → C.Cut) : Grid T C :=
  make (fun F A => (W.X F A).sub (U F A))
    (fun e => (W.arrow e).subMap (U e.srcF e.srcA) (U e.tgtF e.tgtA))

def quot [C.Coker] (U : Face → HMat ℕ → C.Cut) : Grid T C :=
  make (fun F A => (W.X F A).quot (U F A))
    (fun e => (W.arrow e).quotMap (U e.srcF e.srcA) (U e.tgtF e.tgtA))

def incl [C.Reg] (U : Face → HMat ℕ → C.Cut) (F : Face) (A : HMat ℕ) : C.Arr :=
  (W.X F A).incl (U F A)

def proj [C.Coker] (U : Face → HMat ℕ → C.Cut) (F : Face) (A : HMat ℕ) : C.Arr :=
  (W.X F A).proj (U F A)

section Stack
variable {ι : Type*} [Finite ι]

/-- Stacks used in `Grid.stack`. -/
def stackAt (s : C.StackShape ι) (Z : ι → Grid T C) (F : Face) (A : HMat ℕ) :
    C.Stack ι :=
  s.make (fun i => (Z i).X F A)

/-- Pointwise coproduct. -/
def stack (s : C.StackShape ι) (Z : ι → Grid T C) : Grid T C :=
  make (fun F A => (stackAt s Z F A).total)
    (fun e => s.block fun i => (Z i).arrow e)

end Stack

/-! ## Unfolding lemmas -/

section
variable (φ : C.Map D)

@[simp] theorem map_X (F A) :
    (W.map φ).X F A = φ.ob (W.X F A) := rfl

@[simp] theorem map_d (F p A) :
    (W.map φ).d F p A = φ.arr (W.d F p A) := rfl

@[simp] theorem map_mark (F H A t) :
    (W.map φ).mark F H A t = φ.arr (W.mark F H A t) := rfl

@[simp] theorem map_res (F G A) :
    (W.map φ).res F G A = φ.arr (W.res F G A) := rfl

theorem map_arrow (e) :
    (W.map φ).arrow e = φ.arr (W.arrow e) := by
  unfold map
  rw [make_arrow]
end

section
variable [C.Tensor] (X : C.Ob)

@[simp] theorem tensorLeft_X (F A) :
    (W.tensorLeft X).X F A = X * W.X F A := rfl

@[simp] theorem tensorLeft_d (F p A) :
    (W.tensorLeft X).d F p A = X.id * W.d F p A := rfl

@[simp] theorem tensorLeft_mark (F H A t) :
    (W.tensorLeft X).mark F H A t = X.id * W.mark F H A t := rfl

@[simp] theorem tensorLeft_res (F G A) :
    (W.tensorLeft X).res F G A = X.id * W.res F G A := rfl

theorem tensorLeft_arrow (e) :
    (W.tensorLeft X).arrow e = X.id * W.arrow e := by
  unfold tensorLeft
  rw [make_arrow]
end

section
variable [C.Tensor] (X : C.Ob)

@[simp] theorem tensorRight_X (F A) :
    (W.tensorRight X).X F A = W.X F A * X := rfl

@[simp] theorem tensorRight_d (F p A) :
    (W.tensorRight X).d F p A = W.d F p A * X.id := rfl

@[simp] theorem tensorRight_mark (F H A t) :
    (W.tensorRight X).mark F H A t = W.mark F H A t * X.id := rfl

@[simp] theorem tensorRight_res (F G A) :
    (W.tensorRight X).res F G A = W.res F G A * X.id := rfl

theorem tensorRight_arrow (e) :
    (W.tensorRight X).arrow e = W.arrow e * X.id := by
  unfold tensorRight
  rw [make_arrow]
end

section
variable [C.Reg] (U : Face → HMat ℕ → C.Cut)

@[simp] theorem sub_X (F A) :
    (W.sub U).X F A = (W.X F A).sub (U F A) := rfl

@[simp] theorem sub_d (F p A) :
    (W.sub U).d F p A = (W.d F p A).subMap (U F A) (U F (A + p.wt)) := rfl

@[simp] theorem sub_mark (F H A t) :
    (W.sub U).mark F H A t = (W.mark F H A t).subMap (U F A) (U F (A + H)) := rfl

@[simp] theorem sub_res (F G A) :
    (W.sub U).res F G A = (W.res F G A).subMap (U F A) (U G A) := rfl

theorem sub_arrow (e) :
    (W.sub U).arrow e = (W.arrow e).subMap (U e.srcF e.srcA) (U e.tgtF e.tgtA) := by
  unfold sub
  rw [make_arrow]
end

section
variable [C.Coker] (U : Face → HMat ℕ → C.Cut)

@[simp] theorem quot_X (F A) :
    (W.quot U).X F A = (W.X F A).quot (U F A) := rfl

@[simp] theorem quot_d (F p A) :
    (W.quot U).d F p A = (W.d F p A).quotMap (U F A) (U F (A + p.wt)) := rfl

@[simp] theorem quot_mark (F H A t) :
    (W.quot U).mark F H A t = (W.mark F H A t).quotMap (U F A) (U F (A + H)) := rfl

@[simp] theorem quot_res (F G A) :
    (W.quot U).res F G A = (W.res F G A).quotMap (U F A) (U G A) := rfl

theorem quot_arrow (e) :
    (W.quot U).arrow e = (W.arrow e).quotMap (U e.srcF e.srcA) (U e.tgtF e.tgtA) := by
  unfold quot
  rw [make_arrow]
end

section
variable {ι : Type*} [Finite ι] (s : C.StackShape ι) (Z : ι → Grid T C)

@[simp] theorem stack_X (F A) :
    (stack s Z).X F A = (stackAt s Z F A).total := rfl

@[simp] theorem stack_d (F p A) :
    (stack s Z).d F p A = s.block (fun i => (Z i).d F p A) := rfl

@[simp] theorem stack_mark (F H A t) :
    (stack s Z).mark F H A t = s.block (fun i => (Z i).mark F H A t) := rfl

@[simp] theorem stack_res (F G A) :
    (stack s Z).res F G A = s.block (fun i => (Z i).res F G A) := rfl

theorem stack_arrow (e) :
    (stack s Z).arrow e = s.block (fun i => (Z i).arrow e) := by
  unfold stack
  rw [make_arrow]
end

end Grid

/-- Apply a (strict monoidal) functor. -/
def PadGrid.map (W : PadGrid T C) (φ : C.Map D) : PadGrid T D where
  grid s := (W.grid s).map φ
  mul s t F G A B := φ.arr (W.mul s t F G A B)

end C05
end OAI.NumberTheory.BSD.RADCOM
