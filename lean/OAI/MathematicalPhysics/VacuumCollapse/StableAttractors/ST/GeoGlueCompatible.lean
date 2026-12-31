module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGluePiece

/-!
# Open gluing data

Gluing along open pieces given locally by compatible isometries and with
closed graph. For open images without specifying coordinates of overlap,
it is often simplest to use an equivalence relation.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

open Set Filter
open scoped Topology

set_option autoImplicit false

variable {I : Type}

/-- Open gluing input on a family: a closed equivalence relation, diagonal on
each piece, locally given by oriented isometries. The relation should imply
domain membership. -/
structure Compatible (S : I → ST) (k : ℕ∞)
    (R : (i j : I) → S i → S j → Prop) : Prop where
  mem : ∀ ⦃i j x y⦄, R i j x y → x ∈ (S i).pts
  refl : ∀ ⦃i x⦄, x ∈ (S i).pts → R i i x x
  diag : ∀ ⦃i x y⦄, R i i x y → x = y
  symm : ∀ ⦃i j x y⦄, R i j x y → R j i y x
  trans : ∀ ⦃i j l x y z⦄, R i j x y → R j l y z → R i l x z
  closed : ∀ ⦃i j x y⦄, x ∈ (S i).pts → y ∈ (S j).pts →
    (x, y) ∈ closure {p | R i j p.1 p.2} → R i j x y
  germ : ∀ ⦃i j x y⦄, R i j x y →
    ∃ f, (S i).OpenPieceAt (S j) k f x ∧ ∀ᶠ p in 𝓝[(S i).pts] x, R i j p (f p)

/-- Open gluing output. -/
structure Glued (S : I → ST) (k : ℕ∞) (R : (i j : I) → S i → S j → Prop)
    (G : ST) (e : (i : I) → S i → G) : Prop where
  regular : G.Regular k
  piece : ∀ i, (S i).OpenPiece G k (e i)
  cover : ∀ p ∈ G.pts, ∃ i, p ∈ e i '' (S i).pts
  eq : ∀ ⦃i j x y⦄, x ∈ (S i).pts → y ∈ (S j).pts →
    (e i x = e j y ↔ R i j x y)
  sc : Countable I → (∀ i, (S i).SC) → G.SC
  open_ : (∀ i, (S i).Open) → G.Open

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
