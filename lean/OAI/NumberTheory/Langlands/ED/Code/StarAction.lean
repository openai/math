module

public import OAI.NumberTheory.Langlands.ED.Code.Star
public import OAI.NumberTheory.Langlands.ED.Code.Matching
public import OAI.NumberTheory.Langlands.CopyArrays
public import OAI.NumberTheory.Langlands.ED.Row

/-!
# Star-shaped crossings in a pencil

Interpretation and signs:

* A `Stripe` of positive degree gives an inclusion `inc` into an array
  of copies, as well as a test `test` out of (the same shape of)
  array. Curve bases are fixed automatically. Array coordinate order
  is translate then sample point. Test uses the residue weights.
* On the positive side of a star we use `inc` (`Batch.left`).
  On the negative side use `test` (`Batch.testSide`, degree the
  **opposite** of that on the curve).
  The latter has kernel an `inc` too (`Batch.right`).
* Maps between arrays for the crossings are just given by the scalar
  matrices `wire`.
* These give the positive-to-negative maps. For the anchor stars
  they factor through a middle object of explicit form, with the
  positive legs surjective, negative legs injective. They split
  upon composing with width steps (paying certificates), which
  helps ensure strictness too.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix


open scoped Ac

variable [Division] [TorsionData] [Phases] {I J n : Type}

open scoped Classical in
/-- A choice of ordered code basis in positive degree; extended arbitrarily. -/
def orderedWord (d : ℤ) (u : P) : Fin d.toNat → code d u :=
  if h : Nonempty (Module.Basis (Fin d.toNat) K0 (code d u)) then
    fun i => Classical.choice h i
  else 0

variable [Fintype n] {C : Ac}

namespace Stripe

open scoped Classical in
/-- Entries as functions of a width parameter. -/
def val (s : Stripe I n) (S : Panel J) (a : I × J) (b : s.Coord) (y : n → P) : K0 :=
  if a.1 = b.1 then
    interpolate s.d (s.u b.1) (S.pt a.2) (orderedWord s.d (s.u b.1) b.2).val (s.row ⬝ᵥ y)
  else 0

variable [Finite I] [Finite J]

/-- Object mapped into the array. -/
abbrev inObj (s : Stripe I n) (A : Diagram n C) :=
  copies s.Coord (A (-s.width))

/-- Object of test outputs. -/
abbrev outObj (s : Stripe I n) (A : Diagram n C) :=
  copies s.Coord (A s.width)

def inc (s : Stripe I n) (S : Panel J) (A : Diagram n C) :
    Mor (s.inObj A) (copies (I × J) (A 0)) :=
  bipro.matrix (fun a b => A.act _ _ (s.val S a b))

def test (s : Stripe I n) (S : Panel J) (A : Diagram n C) :
    Mor (copies (I × J) (A 0)) (s.outObj A) :=
  bipro.matrix (fun b a => A.act _ _ (S.w a.2 • s.val S a b))

end Stripe

/-- All entries lie in the range on arrows. -/
def BySections (A : Diagram n C) {W V} [Finite I] [Finite J]
    (f : Mor (copies I (A W)) (copies J (A V))) : Prop :=
  ∀ j i, ∃ a : Division.Arrow W V, bipro.entry f j i = A.map a

section
variable (A : Diagram n C) {W V : Width n} [Finite I] [Finite J]

/-- Split on the left upon paying any section of a fixed twice-square width. -/
structure PaidMono (f : Mor (copies I (A W)) (copies J (A V))) : Prop where
  sections : BySections A f
  split : ∃ r, ∀ U, U-W = twice r → ∀ a : Division.Arrow W U,
    ∃ g : Mor (copies J (A V)) (copies I (A U)),
      BySections A g ∧ f ≫ₐ g = bipro.map (fun _ => A.map a)

/-- Split on the right upon paying any section of a fixed twice-square width. -/
structure PaidEpi (f : Mor (copies I (A W)) (copies J (A V))) : Prop where
  sections : BySections A f
  split : ∃ r, ∀ U, V-U = twice r → ∀ a : Division.Arrow U V,
    ∃ g : Mor (copies J (A U)) (copies I (A W)),
      BySections A g ∧ g ≫ₐ f = bipro.map (fun _ => A.map a)

end

/-- Composite with an outgoing arrow is an inflation. -/
def StartsInflation (T : Target C) {X Y : C} (f : Mor X Y) : Prop :=
  ∃ (Z R : C) (g : Mor Y Z) (h : Mor Z R), T.short (f ≫ₐ g) h

/-- Composite with an incoming arrow is a deflation. -/
def EndsDeflation (T : Target C) {X Y : C} (f : Mor X Y) : Prop :=
  ∃ (R Z : C) (g : Mor R Z) (h : Mor Z X), T.short g (h ≫ₐ f)

abbrev central (A : Diagram n C) (B : Mat) (L : Rows n) :=
  copies (Middle B) (A (middleWidth B L))

def wireMap (T : Target C) (X : C) (B : Mat) (u : Plane) [Finite I] [Finite J]
    (r s : Batch I J) :
    Mor (copies (I × J) X) (copies (I × J) X) :=
  bipro.matrix (fun b a => T.scalar (wire B u r s b a) X)

section
variable [Finite I] [Finite J]

/-- The two stars in the target. -/
structure Spokes (T : Target C) (A : Diagram n C) (c : Config I J)
    (B : Mat) (u : Plane) (L : Rows n) where
  fromPos (j : Bool) : Mor (((c.pos j).left B u L).inObj A) (central A B L)
  toNeg (k : Bool) : Mor (central A B L) (((c.neg k).testSide B u L).outObj A)
  paidPos (j) : PaidEpi A (fromPos j)
  paidNeg (k) : PaidMono A (toNeg k)
  comm (j k) (star : j = false ∨ k = false) :
    fromPos j ≫ₐ toNeg k =
      ((c.pos j).left B u L).inc (c.pos j).panel A ≫ₐ
        wireMap T (A 0) B u (c.pos j) (c.neg k) ≫ₐ
        ((c.neg k).testSide B u L).test (c.neg k).panel A

end

/-- Consequences in a full pencil module. -/
structure PencilStars (T : Target C) (A : Diagram n C) : Prop where
  spokes {I J : Type} [Fintype I] [Fintype J] {c : Config I J} {B}
      (hc : c.OK B) (u L) :
    Nonempty (Spokes T A c B u L)
  starts {I J : Type} [Finite I] [Finite J] {W V}
      {f : Mor (copies I (A W)) (copies J (A V))}
      (h : PaidMono A f) : StartsInflation T f
  ends {I J : Type} [Finite I] [Finite J] {W V}
      {f : Mor (copies I (A W)) (copies J (A V))}
      (h : PaidEpi A f) : EndsDeflation T f
  paid {I J : Type} [Fintype I] [Fintype J] {S : Panel J} (hS : S.OK)
      {s : Stripe I n} (hs : s.Good S) :
    PaidMono A (s.inc S A) ∧ PaidEpi A (s.test S A)
  short {I J : Type} [Fintype I] [Fintype J] {S : Panel J} (hS : S.OK)
      {s : Stripe I n} (hs : s.Good S) :
    T.short (s.inc S A) ((s.comp S).test S A)
  /-- If the ratio is defined, the array inclusion contains a theta-coded column. -/
  lift {I J : Type} [Fintype I] [Fintype J] {S : Panel J} (hS : S.OK)
      {s : Stripe I n} (hs : s.Good S)
      (hd : Denominators A s.row) (b : I → P) {g : I → P → K0}
      (hg : ∀ i, g i ∈ code (s.d-1) (s.u i-b i)) :
    ∃ f : Mor (A 0) (s.inObj A), ∀ i j,
      f ≫ₐ s.inc S A ≫ₐ bipro.proj _ (i,j) =
        T.scalar (g i (S.pt j)) (A 0) ≫ₐ ratio A s.row (S.pt j + b i) 0
  /-- Isomorphism between widths, assuming denominators in one direction. -/
  shift {p} (hd : Denominators A p) {W V} (r : ℚ)
      (hw : V-W = r • Width.sq p) : Nonempty (IsoA (A W) (A V))
  /-- Isomorphism for the middle width. -/
  middle {B : Mat} (hs : B.IsSymm) (hb : B.det ≠ 0) {L : Rows n}
      (h : ∀ p : Dir, vp p ᵥ* L ≠ 0 → Denominators A (vp p ᵥ* L)) :
    Nonempty (IsoA (A 0) (A (middleWidth B L)))

class StarLaw : Prop where
  stars {n : Type} [Fintype n] {C : Ac.{0}} {T : Target C} (hT : T.Effective)
      {A : Diagram n C} (hA : IsPencil T Set.univ A) :
    PencilStars T A

end OAI.NumberTheory.Langlands.ED.Code
