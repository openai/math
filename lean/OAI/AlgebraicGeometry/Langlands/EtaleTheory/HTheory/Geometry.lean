module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Lens
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Lefschetz
public import OAI.NumberTheory.Langlands.AG.ImIdeal
public import OAI.NumberTheory.Langlands.AG.QIdeal.Ops

/-!
# Geometry package for the diagonal argument

Compared with smooth proper schemes and projective bundles, the additional
geometry concerns point ideals, their Frobenius powers and fixed loci.

Two other inputs are the separate `CartierAPI` (a stamped ideal on a
reduced scheme with dense good set determines the stamp line) and
`TestChartAPI` (connecting varieties to projective space via charts;
integral refinement).
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space QIdeal

variable {K : Type} [Field K] {X Y : Over (spec K)}

-- Explicit domain for diagrams over Spec K.
def raw (x : basePt K ⟶ X) : spec K ⟶ X.left := x.left

def ptIdeal (x : basePt K ⟶ X) : QIdeal X.left := imIdeal (raw x)

/-- Ideal of a finite union of points. -/
structure PointsLocus (J : QIdeal X.left) (k : ℕ) : Prop where
  product : ∃ x : Fin k → (basePt K ⟶ X), Function.Injective x ∧ J = ∏ i, ptIdeal (x i)
  discrete : ∃ (W : Over (spec K)) (j : W ⟶ X), J.Defines j.left ∧ SP W ∧
    ∃ f : Fin k → (basePt K ⟶ W), Pieces f

/-- Frobenius-type power transformation. -/
structure PointPower (q : ℕ) (I J : QIdeal X.left) : Prop where
  good : J.good = I.good
  stamp {Y : Space ℤ} (f : Y ⟶ X.left) (s : Stamp Y) :
    s.ideal = I.pull f → J.pull f = s.ideal ^ q

structure Geometry (K : Type) [Field K] : Prop extends Forms K, Cones K where
  etale_id (U : Space ℤ) : Etale (𝟙 U)
  point_defines {X : Over (spec K)} (hx : SP X) (x : basePt K ⟶ X) :
    (ptIdeal x).Defines x.left
  point_disjoint {X : Over (spec K)} (hx : SP X) {x y : basePt K ⟶ X} :
    x ≠ y → Disjoint (ptIdeal x).vanishing (ptIdeal y).vanishing
  point_good {X : Over (spec K)} (hx : CSP X) {d : ℕ} (hd : 0 < d)
      (hxd : dim X.left = d) (x : basePt K ⟶ X) :
    (ptIdeal x).good.Nonempty
  slice {X : Over (spec K)} {d : ℕ} (S : Square X d)
      (I : QIdeal S.Y.left) (hI : I.Defines S.diag.left) (x : basePt K ⟶ X) :
    I.pull (S.slice x).left = ptIdeal x
  graph {X : Over (spec K)} {d : ℕ} (S : Square X d)
      (I : QIdeal S.Y.left) (hI : I.Defines S.diag.left)
      {p : ℕ} [Fact p.Prime] [CharP K p] (hp : InChar p X.left)
      {n : ℕ} (hn : 0 < n) (g : X ⟶ X)
      (h : X.left ⟶ X.left) (hg : g.left = hp.power n ≫ h) :
    Finite (FixedPts g) ∧ PointsLocus (I.pull (S.pair g (𝟙 X)).left) (Nat.card (FixedPts g))
  power {X Y : Over (spec K)} (hx : SP X) (hy : SP Y)
      {p : ℕ} [Fact p.Prime] [CharP K p] (hp : InChar p X.left)
      {n : ℕ} (hn : 0 < n) (g : X ⟶ Y)
      (h : X.left ⟶ Y.left) [IsIso h] (hg : g.left = hp.power n ≫ h)
      (x : basePt K ⟶ X) :
    PointPower (p^n) (ptIdeal x) ((ptIdeal (x ≫ g)).pull g.left)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
