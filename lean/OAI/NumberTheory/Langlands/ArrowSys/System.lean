module

public import OAI.NumberTheory.Langlands.AbelShear
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Predicate arrows

A presentation of systems of positive primitive predicates (Paper 7,
wave-presentations, "Linear equations in the lattice order").
It applies to *unbounded* contexts as well: the predicates need not have
top or bottom; projecting away coordinates and setting coordinates to
zero still make sense.

`ArrowSys` comprises axioms (1)–(3) of `Wv:interpolation:def:predicates`,
in the variant without bounds. Axiom (4) is the separate `Beck`. It
is sometimes automatic, e.g. in the presence of a grading-compatible
length. Bracketings and reorderings in these axioms use the canonical
biproduct isomorphisms.
-/

@[expose] public section

universe u

namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- A system of predicate arrows on an additive category, with a pair
operation, isomorphism transports, direct images along projections and
inverse images along coordinate inclusions. -/
structure ArrowSys {C : Ac.{u}} (P : C → Type u) [∀ X, PartialOrder (P X)] where
  /-- Whether passing along a given map sends the first predicate into
  the second. -/
  arr {X Y} : P X → Mor X Y → P Y → Prop
  arr_zero {X Y} (x : P X) (y : P Y) : arr x 0 y
  arr_add {X Y} {x : P X} {y : P Y} {f g} :
    arr x f y → arr x g y → arr x (f + g) y
  arr_neg {X Y} {x : P X} {y : P Y} {f} : arr x f y → arr x (-f) y
  arr_id {X} {x y : P X} : arr x (aid X) y ↔ x ≤ y
  arr_seq {X Y Z} {x : P X} {y : P Y} {z : P Z} {f g} :
    arr x f y → arr y g z → arr x (f ≫ₐ g) z

  pair {X Y} : P X → P Y → P (bip X Y)
  pair_fst {X Y} (x : P X) (y : P Y) : arr (pair x y) bip.fst x
  pair_snd {X Y} (x : P X) (y : P Y) : arr (pair x y) bip.snd y
  pair_inl {X Y} (x : P X) (y : P Y) : arr x bip.inl (pair x y)
  pair_inr {X Y} (x : P X) (y : P Y) : arr y bip.inr (pair x y)

  /-- Transport. -/
  tr {X Y} : IsoA X Y → P X → P Y
  tr_hom {X Y} (e : IsoA X Y) (x : P X) : arr x e.hom (tr e x)
  tr_inv {X Y} (e : IsoA X Y) (x : P X) : arr (tr e x) e.inv x

  /-- First projection. -/
  fst {X Y} : P (bip X Y) → P X
  arr_fst {X Y Z} {x : P (bip X Y)} {f} {z : P Z} :
    arr (fst x) f z ↔ arr x (bip.fst ≫ₐ f) z

  /-- Fiber at zero of the first coordinate. -/
  ker {X Y} : P (bip X Y) → P Y
  arr_ker {X Y Z} {x : P (bip X Y)} {f} {z : P Z} :
    arr z f (ker x) ↔ arr z (f ≫ₐ bip.inr) x

namespace ArrowSys

variable {C : Ac} {P : C → Type _} [∀ X, PartialOrder (P X)] (A : ArrowSys P)

/-- Interchange of setting to zero and projecting away. -/
def Beck : Prop :=
  ∀ {X Y Z} (x : P (bip (bip X Y) Z)),
    A.ker (A.fst x) = A.fst (A.ker (A.tr (bip.assoc X Y Z) x))

/-- Conditions for top and bottom. -/
structure Bounds [∀ X, BoundedOrder (P X)] : Prop where
  arr_top {X Y} (x : P X) (f : Mor X Y) : A.arr x f ⊤
  arr_bot {X Y} (y : P Y) (f : Mor X Y) : A.arr ⊥ f y

variable {X Y : C}

/-- `y + f(x)`. -/
def addImage (x : P X) (f : Mor X Y) (y : P Y) : P Y :=
  A.fst (A.tr ((bip.shear f).trans (bip.swap X Y)) (A.pair x y))

/-- `x ∩ f⁻¹(y)`. -/
def restrict (x : P X) (f : Mor X Y) (y : P Y) : P X :=
  A.ker (A.tr ((bip.shear f).trans (bip.swap X Y)) (A.pair x y))

end ArrowSys
end OAI.NumberTheory.Langlands
