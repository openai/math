module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Studio

/-! Ambient unary pitch tables, the data needed for identifying visible
width fees across placements in different words. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {X : C}

abbrev Channel (w : Tree) := w.channel → ℤ

/-- Unary yaw operators for integral rows. -/
structure Yaw (X : C) where
  y (w : Tree) (n : Channel w) : Mor (w.eval X) (w.eval X)

/-- Reindexing and left-cylinder rules for yaw. -/
structure Yaw.Coherent (h : Yaw X) : Prop where
  perm {w v : Tree} (e : w.pos ≃ v.pos) (n : Channel w) (m : Channel v) :
    n ≠ 0 → (∀ i j, m (e i,j) = n (i,j)) →
    h.y w n ≫ₐ (Tree.reindex e X).hom = (Tree.reindex e X).hom ≫ₐ h.y v m
  cyl {w : Tree} (v : Tree) (n : Channel w) (m : Channel (w.pair v)) :
    n ≠ 0 → (∀ i, m (Tree.fst i) = n i) → (∀ i, m (Tree.snd i) = 0) →
    h.y (w.pair v) m = h.y w n ▷ₐ v.eval X

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
