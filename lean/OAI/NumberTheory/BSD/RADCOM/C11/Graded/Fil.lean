module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Canon
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Defs
public import Mathlib.Order.Cover

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

@[ext] structure Fil (C : Sheet) (γ : Type) [Finite γ] where
  base : C.Ob
  cell : γ → C.Slice
  stack : C.Stack γ

namespace Fil
variable {C : Sheet} {γ : Type} [Finite γ] (f : C.Fil γ)

/-- Graded object. -/
abbrev gr : C.Ob := f.stack.total

abbrev lo (i : γ) : C.Cut := (f.cell i).lo
abbrev hi (i : γ) : C.Cut := (f.cell i).hi

structure Valid : Prop where
  cell (i) : (f.cell i).Valid
  host (i) : (f.cell i).host = f.base
  obj (i) : (f.cell i).obj = f.stack.part i

structure Chain [LinearOrder γ] : Prop extends f.Valid where
  step {i j : γ} : i ⋖ j → f.hi i = f.lo j
  first {i : γ} : IsMin i → f.lo i = ⊥
  last {i : γ} : IsMax i → f.hi i = f.base.full
  empty : IsEmpty γ → f.base.full = ⊥

/-- Grading on cuts. -/
def cut (U : C.Cut) : C.Cut := f.stack.box fun i => (f.cell i).push U

/-- Pullback of the projection of a cut of the graded object. -/
def pull (i : γ) (V : C.Cut) : C.Cut := (f.cell i).pull ((f.stack.pr i).map V)

variable (g : C.Fil γ)

/-- Filtered map. -/
structure Span (x : C.Arr) : Prop where
  src : f.Valid
  tgt : g.Valid
  arr : x :ₒ f.base ⟶ g.base
  lo (i) : x.map (f.lo i) ≤ g.lo i
  hi (i) : x.map (f.hi i) ≤ g.hi i

/-- Grading of a filtered map. -/
def act (x : C.Arr) : C.Arr :=
  f.stack.diag g.stack fun i => (f.cell i).act (g.cell i) x

structure Over (x y : C.Arr) : Prop extends f.Span g x where
  act : f.act g x = y

variable [C.Ab]

/-- Canonical grading. -/
def ofCuts (X : C.Ob) (lo hi : γ → C.Cut) : C.Fil γ where
  base := X
  cell i := X.slice (lo i) (hi i)
  stack := OAI.NumberTheory.BSD.RADCOM.Sheet.stack fun i => X.cell (lo i) (hi i)

end Fil
end OAI.NumberTheory.BSD.RADCOM.Sheet
