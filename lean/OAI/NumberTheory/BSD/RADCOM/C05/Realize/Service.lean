module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Input
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Scales
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldGood
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Warm
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

/-- A good world, with initial terms satisfying the dispersion hypotheses,
provides the two diagram laws in an ultrapower. -/
class GridProduction [UPTheory] : Prop where
  produce {T : Tower} [T.Laws]
      {C : Sheet} [C.Length] [C.Complete] [C.Ab] [C.Tensor] [C.Rectangle]
      [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
      (scales : Scales C) {W : World T C} [W.Good] {p : Pairs}
      (hp : p.Valid W.k W.pool)
      (warm : W.Warm (p.work W.pool))
      (U : Ultrafilter ℕ) [FreeUl U] :
    GridInput W.k p (W.toPadGrid.map (UP.diag U C))

end OAI.NumberTheory.BSD.RADCOM.C05
