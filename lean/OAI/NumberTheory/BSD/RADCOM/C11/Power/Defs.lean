module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Fil
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensors
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.GoodSplit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Finset

variable {C : Sheet} [C.Tensor]

/-- Lexicographic product: slice by s (tensored with a whole object), then
slice further by t (likewise tensored). -/
def Slice.lex (s t : C.Slice) : C.Slice :=
  (s * t.host.whole).thenDo (s.obj.whole * t)

/-- Lexicographic product of a list. -/
def Slice.lexList : List C.Slice → C.Slice
| [] => 1
| s::ss => if ss.isEmpty then s else s.lex (lexList ss)

variable {γ : Type} [Finite γ] (f : C.Fil γ)

/-- Lexicographic product filtration on a word. -/
def Fil.power (I : Type) [Fintype I] : C.Fil (I → γ) where
  base := univ.ten fun _ : I => f.base
  cell x := Slice.lexList (univ.toList.map fun i => f.cell (x i))
  stack := f.stack.word I

/-- Literal tensor cells; unlike `power`, not intended to chain. -/
def Fil.thin (I : Type) [Fintype I] : C.Fil (I → γ) where
  base := univ.ten fun _ : I => f.base
  cell x := univ.ten fun i => f.cell (x i)
  stack := f.stack.word I

end OAI.NumberTheory.BSD.RADCOM.Sheet
