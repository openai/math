module

public import OAI.NumberTheory.BSD.C11.E.Grid.WordSlot
public import OAI.NumberTheory.BSD.C11.E.Grid.Reshape

/-!
# Compatible torsion grids on words

This is the data enabling us to work simultaneously with section tests
on all words. The whole ring of functions on a product grid is to act,
not just products of functions in individual positions.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
namespace OAI.NumberTheory.BSD.C11
open D

variable {C C' : Stage} {V : C.Obj} {V' : C'.Obj} {α P S P' S' : Type}

/-- Compatibility along insertion into a larger grid:
site function actions must expand to those of functions independent
of the additional axes. Likewise for shifts (supported on the old axes). -/
structure D.Display.Amplifies (g : Display V P S) (h : Display V' P' S')
    (f : V.End → V'.End) (j : P → P') (e : S' → S) : Prop where
  rho (a : Site P S → Kalg) :
    f (g.ρ a) = h.ρ (fun x => a (e x.1, x.2 ∘ j))
  shift (b : P' → Tors) (hb : ∀ i, i ∉ Set.range j → b i = 0) :
    f (g.shift (b ∘ j)) = h.shift b

variable [C.Tensor]

/-- Displays on a letter and all words. `α` are the axes for the word script;
`P` are the axes in the auxiliary geometry. -/
structure PowGrid (V : C.Obj) (α P S : Type) where
  one : Display V P S
  word (w : Word V α) : Display w.obj (w.idx × P) (w.idx → S)

/-- Common scalars and compatibility with insertion of words, including
permutation/frame changes. -/
structure PowGrid.Coherent (g : PowGrid V α P S) : Prop where
  scal (w : Word V α) : (g.word w).scal = g.one.scal
  single (w : Word V α) (i : w.idx) :
    g.one.Amplifies (g.word w) (w.slot i).end (Prod.mk i) (fun s => s i)
  embed (w v : Word V α) (j : w.idx → v.idx) (p : Slot w.obj v.obj)
      (hj : Function.Injective j) (hp : ∀ i, p.comp (w.slot i) = v.slot (j i)) :
    (g.word w).Amplifies (g.word v) p.end (Prod.map j id) (fun s => s ∘ j)

end OAI.NumberTheory.BSD.C11
