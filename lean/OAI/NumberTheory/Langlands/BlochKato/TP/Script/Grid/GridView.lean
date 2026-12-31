module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridTensor
public import OAI.NumberTheory.Langlands.AI.ColumnsAI
public import OAI.NumberTheory.Langlands.AF.ColumnsBasic
public import OAI.NumberTheory.Langlands.AFExact

/-!
# Viewing a grid through an exact functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

namespace Grid

variable {C D E : Ac.{0}} [Abel C] [Abel D] [Abel E]
  {P Q R : Type} [SemilatticeSup P] [Nonempty P] [SemilatticeSup Q] [Nonempty Q]
  [SemilatticeSup R] [Nonempty R]
  (g : Grid C P)

def map (F : AF C D) (h : F.Exact) : Grid D P where
  obj p := F (g.obj p)
  inc e := F.map (g.inc e)
  monic e := h.map_monic (g.monic e)
  trans e e' := by rw [← F.map_seq, g.trans]

/-- The target grid, restricted to a slice, identified with the image of the
source grid by an exact functor. -/
structure View (g' : Grid D Q) (j : P → Q) (F : AF C D) where
  mono : Monotone j
  exactF : F.Exact
  frame (p : P) : IsoA (F (g.obj p)) (g'.obj (j p))
  natural {p q : P} (h : p ≤ q) : F.Carries (frame p) (frame q) (g.inc h) (g'.inc (mono h))

def viewMap (F : AF C D) (h : F.Exact) : g.View (g.map F h) id F where
  mono := monotone_id
  exactF := h
  frame _ := .refl _
  natural _ := F.carries_map _

namespace View

variable {g} {g' : Grid D Q} {g'' : Grid E R}
  {j : P → Q} {k : Q → R} {F : AF C D} {G : AF D E}

def trans (u : g.View g' j F) (v : g'.View g'' k G) : g.View g'' (k ∘ j) (F.seq G) where
  mono := v.mono.comp u.mono
  exactF := fun _ _ _ _ _ h => v.exactF (u.exactF h)
  frame p := (G.iso (u.frame p)).trans (v.frame (j p))
  natural h := (u.natural h).through (v.natural _)

def pre {F' : AF C D} (u : g.View g' j F) (h : F'.Exact) (e : AI F' F) :
    g.View g' j F' where
  mono := u.mono
  exactF := h
  frame p := (e.app _).trans (u.frame p)
  natural h := e.pre_carries (u.natural h)

end View
end Grid
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
