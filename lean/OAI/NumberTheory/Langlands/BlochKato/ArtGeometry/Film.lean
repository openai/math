module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Window
public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Setting
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.GlobalBase

/-!
# Spreading input to trace comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false


open Var

variable {F : Type} [Field F]

structure Print (R : Stage F) (x : Piece F) where
  P : Over (spec R)
  base : Change R.inc P x.X
  smooth : Smooth P.hom
  proper : Proper P.hom
  pure : FibersPureDim P.hom x.d
  proj : ProjMap P.hom
  window : Nonempty (Window P x.d)

structure Film {R : Stage F} {x y : Piece F}
    (i : Print R x) (j : Print R y) (w : Wire x y) where
  W : QC (Box i.P j.P).left
  rank : W.HasRank w.r
  iso : (QC.pull (i.base.box j.base).top).obj W ≅ w.V

class FilmAPI : Prop where
  produce {F : Type} [Field F] [CharZero F]
    {x y : Piece F} (w : Wire x y) (u : Wire y x) :
    ∃ (R : Stage F) (i : Print R x) (j : Print R y),
      Nonempty (Film i j w) ∧ Nonempty (Film j i u)

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
