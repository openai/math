module

public import Mathlib.Algebra.BigOperators.Finprod
public import OAI.NumberTheory.EllipticRank.Housing.Basic

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

abbrev Stock.Scalar {d} (S : Stock d) := S.slot → S.slot → ℤ

section Scalar
variable {d : ℕ} (S : Stock d)

/-- Signed partial permutation preserving color. -/
structure Scalar (u : S.Scalar) : Prop where
  trit (z x) : |u z x| ≤ 1
  row {z x x'} : u z x ≠ 0 → u z x' ≠ 0 → x = x'
  col {z z' x} : u z x ≠ 0 → u z' x ≠ 0 → z = z'
  color {z x} : u z x ≠ 0 → S.color z = S.color x

def Stock.identity : S.Scalar := fun z x => if z = x then 1 else 0

def Stock.mul (u v : S.Scalar) : S.Scalar := fun z x => ∑ᶠ i, u z i * v i x

def Stock.post (u : S.Scalar) (G : S.Table) : S.Table :=
  fun z x y => ∑ᶠ i, u z i * G i x y

def Stock.pre (G : S.Table) (u : S.Scalar) : S.Table :=
  fun z x y => ∑ᶠ i, G z i y * u i x
end Scalar

/-- Boxes interior-disjoint by separation. -/
def Rect.Apart {d} (R T : Rect d) : Prop :=
  ∃ i, (R.w i + T.w i) / 2 ≤ |R.c i - T.c i|

variable (e : Env) (S : Stock e.d)

/-- Zero criterion: no nonzero-term path normalized to vertical endpoint 1. -/
def Missing (G : S.Table) : Prop :=
  ∀ z x y h, |h| ≤ 1 →
  ∀ p q, CellCone e ((S.place x).withH h) p →
    BrickCone e (S.brick y) q →
    CellCone e ((S.place z).withH h) (p + q) → (p + q) none = 1 →
    G z x y = 0

/-- Every contributing link agrees with a predicted coefficient of the
raw triple product. Such links have interior-disjoint intermediate boxes, covering all
normalized path intermediates between tag-trimmed endpoints if required. -/
structure Vote (F G : S.Table) (z x : S.slot) (v y : S.Y) (c : ℤ) : Prop where
  agrees i : F z i v ≠ 0 → G i x y ≠ 0 → F z i v * G i x y = c
  apart i j : i ≠ j → F z i v ≠ 0 → G i x y ≠ 0 → F z j v ≠ 0 → G j x y ≠ 0 →
    (S.place i).box.Apart (S.place j).box
  cover : c ≠ 0 → ∀ h, |h| ≤ 1 →
    ∀ p q r, CellCone e ((S.place x).withH h) p e.guard →
      BrickCone e (S.brick y) q → BrickCone e (S.brick v) r →
      CellCone e ((S.place z).withH h) (p + q + r) e.guard →
      (p + q + r) none = 1 →
      ∃ i, F z i v ≠ 0 ∧ G i x y ≠ 0 ∧ CellCone e ((S.place i).withH h) (p + q)

/-- Criterion for `F ∘ G = F' ∘ G'` in an action satisfying the square law. -/
def Square (F G F' G' : S.Table) : Prop :=
  ∀ z x v y, ∃ c, Vote e S F G z x v y c ∧ Vote e S F' G' z x y v c

end OAI.NumberTheory.EllipticRank.Housing
