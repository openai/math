module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.CenterAPI

/-! # Geometry output including center properties -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space

structure GeoAPI (K : Type) [Field K] : Prop extends Geometry K where
  diagonalCenter : DiagonalCenter K
  pointCenter {X : Over (spec K)} (hx : CSP X) {d : ℕ} (h : dim X.left = d) (hd : 0 < d)
      (x : basePt K ⟶ X) :
    IsCenter d X (ptIdeal x)
  lensPB {X : Over (spec K)} (hx : SP X) (l : Pic X.left) :
    ∃ L : Lens X l, IsPB 2 L.p L.m
  basePB : IsPB 2 (toBase (proj K 2)) (projO K 2)
  pure {X : Over (spec K)} (hx : CSP X) {d : ℕ} (h : dim X.left = d) :
    PureDim X.left d

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
