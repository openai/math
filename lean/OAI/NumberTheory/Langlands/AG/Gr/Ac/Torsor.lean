module

public import OAI.NumberTheory.Langlands.AG.Gr.Basic
public import OAI.NumberTheory.Langlands.AG.ZariskiDefs

/-! # Torsors -/

@[expose] public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Gr.Ac

variable {k : Type} [CommRing k] {G X Y : Space k} [Gr G]

/-- The space `X` with action `a` is a Zariski locally trivial torsor over `Y` via `f`. -/
structure IsTorsor (a : Ac G X) (f : X ⟶ Y) : Prop where
  inv : a.Invariant f
  unique {A} (x y : X A) (h : f.app x = f.app y) : ∃! g : G A, a.act g x = y
  surj : ZarSurj f

/-- A space for the quotient of a free action. -/
structure QuotSpace (a : Ac G X) where
  space : Space k
  [zariski : Zariski space]
  proj : X ⟶ space
  torsor : a.IsTorsor proj

attribute [instance] QuotSpace.zariski

end OAI.NumberTheory.Langlands.AG.Gr.Ac
