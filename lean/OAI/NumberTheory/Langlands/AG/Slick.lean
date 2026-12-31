module

public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.ECy

/-! Small import abstraction of étale cap compatibility. -/

public section

namespace OAI.NumberTheory.Langlands.AG
open Space _root_.CategoryTheory

class Slick (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [ChartChow k] : Prop where
  et_bsmooth {X Y : Space k} {f : X ⟶ Y}
    (hx : PerfectQP X) (hy : PerfectQP Y) (hf : Etale f) : BSmooth f 0
  et_flat {X Y : Space k} [Good Y] (f : X ⟶ Y) :
    etPull f = (flatOp f).eval

end OAI.NumberTheory.Langlands.AG
