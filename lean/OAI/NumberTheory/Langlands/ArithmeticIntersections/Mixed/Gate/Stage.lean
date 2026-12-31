module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Dock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Ordinary.Ord
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Away
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Reed
public import OAI.NumberTheory.Langlands.Base.PalettesBase
public import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# A docked mixed assembly stage (one top width)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate

open Arith First

variable [HaveSun]

def press {B : Base} [B.Valid] {T : PlaceTower} {C : GField → ℝ} {o : OrdFrame}
    (D : BX.Ordinary B T C o) : Press D.sky :=
  ⟨D.lift.row, fun t v => (D.lift.loc t v).app⟩

structure Stage (B : Base) [B.Valid] (T : PlaceTower) (k : ℕ) where
  o : OrdFrame
  C : GField → ℝ
  D : BX.Ordinary B T C o
  M : Machine o T
  r : B.Home dockU
  m : o.Axes
  W : o.Width
  d : Dock M (press D) r k m W
  E : Reed (T.K k) d.X.Cut

namespace Stage

variable {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  (z : Stage B T k)

@[instance_reducible] def hub : Hub B.R := Hub.ofReed z.d.X z.E

def source : Reed (T.K k) (z.M.Slab (T.K k) z.m z.W) :=
  z.M.reed (T.K k) z.m z.W

structure Valid : Prop where
  display : z.D.Correct
  dock : z.d.Valid z.D.screen (z.m.r (T.K k))⁻¹
  width : 0 < z.W.w
  axes : 0 < z.m.ρ
  source : z.source.Valid (z.m.r (T.K k)) z.W.w
  full : z.E.Full 1 z.W.w
  sync : z.source.Sync z.E z.d.pair
  hub : z.hub.Foundation B.pal (.Iic (T.K k)) 1 z.W.w

end Stage
end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
