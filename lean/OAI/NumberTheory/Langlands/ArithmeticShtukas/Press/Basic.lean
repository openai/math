module

public import OAI.NumberTheory.Langlands.Stock.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# High footprints for single-slot seed graphs

This file is purely algebraic.

Vertices are (word, auxiliary wire). An edge has a stroke at each line
height (only high levels matter) on the page given by (auxiliary ⊗
bare footprint of word). We want to emit edges for elementary active
arrows on the auxiliary, move storage, and adjoin spectator wires.
These are the three staff operations. In particular, whiskering is on
the **left**.

Syntax is kept separate from measurements, e.g. to take different
photographs of a given seed set.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press

open Filter
open scoped Ac

@[ext]
structure Cell (K : Ac.{0}) (Y : Type) where
  y : Y
  X : K

variable {K : Ac} {Y : Type}

@[instance_reducible]
def Cell.lay [Tensor K] (A : K) (u : Cell K Y) : Cell K Y := ⟨u.y, A ⊗ₒ u.X⟩

structure Plate (K : Ac.{0}) (Y : Type) where
  edge : Cell K Y → Cell K Y → Type

variable [Tensor K] {S : Store} (W : Stock K S) (P : Plate K Y)

/-- Operations supplying new edges on demand. -/
structure Staff where
  emit (y : Y) {X X'} (f : W.arr X X') : P.edge ⟨y, X⟩ ⟨y, X'⟩
  move (m : S.Move) {u v} (e : P.edge u v) : P.edge u v
  lay (A : K) {u v} (e : P.edge u v) : P.edge (u.lay A) (v.lay A)

/-- A reading of the seed graph at each level. -/
structure Print (L : Type) where
  page : Y → L → K
  stroke {u v} (e : P.edge u v) (i : L) :
    W.arr (u.X ⊗ₒ page u.y i) (v.X ⊗ₒ page v.y i)

variable {W P} {L : Type} (p : Print W P L)

/-- The page including its auxiliary. -/
abbrev Print.row (u : Cell K Y) (i : L) := u.X ⊗ₒ p.page u.y i

/-- Horizontal identification for a spectator, oriented towards left whiskering. -/
abbrev Print.flat (A : K) (u : Cell K Y) (i : L) :
    IsoA (p.row (u.lay A) i) (A ⊗ₒ p.row u i) :=
  tAssoc A u.X (p.page u.y i)

/-- Arrows ticking along the line graph. -/
structure Print.Clock (tick : L → L → Type) where
  line (y : Y) {i j} : tick i j → Mor (p.page y i) (p.page y j)

variable {p}

abbrev Print.Clock.row {tick} (t : p.Clock tick)
    (u : Cell K Y) {i j} (r : tick i j) : Mor (p.row u i) (p.row u j) :=
  u.X ◁ₐ t.line u.y r

variable [Preorder L]

/-- High-level meaning of staff operations. -/
structure Staff.Clear (s : Staff W P) (p : Print W P L) : Prop where
  emit (y : Y) {X X'} (f : W.arr X X') :
    ∀ᶠ i in atTop, p.stroke (s.emit y f) i = W.A.wr f (p.page y i)
  move (m) {u v} (e : P.edge u v) :
    ∀ᶠ i in atTop, p.stroke (s.move m e) i = W.stored.move m (p.stroke e i)
  lay (A) {u v} (e : P.edge u v) :
    ∀ᶠ i in atTop,
      p.stroke (s.lay A e) i ≫ₐ W.F.map (p.flat A v i).hom =
        W.F.map (p.flat A u i).hom ≫ₐ W.A.wl A (p.stroke e i)

/-- Composition operation, no laws required. -/
structure Plate.Chain (P : Plate K Y) where
  seq {u v w} : P.edge u v → P.edge v w → P.edge u w

/-- The operation recovers composition. -/
def Plate.Chain.Clear (c : P.Chain) (p : Print W P L) : Prop :=
  ∀ ⦃u v w⦄ (e : P.edge u v) (d : P.edge v w),
    ∀ᶠ i in atTop, p.stroke (c.seq e d) i = p.stroke e i ≫ₐ p.stroke d i

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press
