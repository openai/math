module

public import OAI.NumberTheory.Langlands.ED.Action
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
public import OAI.NumberTheory.Langlands.ED.Code.Vector
public import OAI.NumberTheory.Langlands.AbelEnd

/-!
# Matching theta coordinates

Recover an elliptic pencil diagram whose theta arrows give prescribed
operators for all integral directions. The mixed condition is phrased
using determinants of evaluation pairs (Fay relation).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open scoped Ac

/-- Crossed difference expressing a row-addition relation. -/
def fayDiff {R : Type} [Ring R] (F G : P → R) (a b s t : P) : R :=
  (F (s+a)*G (s-a)) * (F (t+b)*G (t-b)) -
  (F (s+b)*G (s-b)) * (F (t+a)*G (t-a))

variable [Phases] [Division] [TorsionData] {n : Type}

/-- Compatibility of candidate operators on all nonzero integral rows. -/
structure Coordinates {R : Type} [Ring R] [Algebra K0 R] (F : (n → ℤ) → P → R) : Prop where
  commute {p q} (hp : p ≠ 0) (hq : q ≠ 0) (x y) :
    Commute (F p x) (F q y)
  pair {p} (hp : p ≠ 0) : IsPair (F p)
  norm {p} (hp : p ≠ 0) : F p 0 = 1
  neg {p} (hp : p ≠ 0) (x) : F (-p) x = F p (-x)
  add {p q} (hp : p ≠ 0) (hq : q ≠ 0) (hne : p+q ≠ 0) (a b s r t) :
    thetaFn (r-t) • (F (p+q) (r+t) * fayDiff (F p) (F q) a b s t) =
      thetaFn (s-t) • (F (p+q) (s+t) * fayDiff (F p) (F q) a b r t)

variable [Fintype n]

/-- A theta arrow, as a function on torsion. -/
def thetaAlong (p : n → P) (t : P) (y : n → P) : K0 :=
  thetaBar t (p ⬝ᵥ y)

/-- Denominators give isomorphisms in the indicated row. -/
def Denominators {C : Ac} (A : Diagram n C) (p : n → P) : Prop :=
  ∀ W, (A.act W (W + Width.sq p) (thetaAlong p 0)).IsIso

open scoped Classical in
/-- Theta arrow ratio, at a given width; used when the denominator is
an isomorphism. -/
def ratio {C : Ac} (A : Diagram n C) (p : n → P) (t : P) (W : Width n) :
    Mor (A W) (A W) :=
  if h : (A.act W (W + Width.sq p) (thetaAlong p 0)).IsIso then
    A.act W _ (thetaAlong p t) ≫ₐ h.iso.inv
  else 0

lemma ratio_comp {C : Ac} {A : Diagram n C} {p} (h : Denominators A p) (t : P)
    {W V} (hw : V-W = Width.sq p) :
    ratio A p t W ≫ₐ A.act W V (thetaAlong p 0) = A.act W V (thetaAlong p t) := by
  have : V = W + Width.sq p := by rw [← hw, add_sub_cancel]
  subst V
  rw [ratio, dite_eq_left (h W), Mor.seq_assoc]
  change _ ≫ₐ (h W).iso.inv ≫ₐ (h W).iso.hom = _
  simp

/-- Matching operators along one row. -/
structure Matches {C : Ac} {X : C} (A : Diagram n C) (e : IsoA X (A 0))
    (p : n → P) (F : P → Mor X X) : Prop where
  denominators : Denominators A p
  commute (t) : e.hom ≫ₐ ratio A p t 0 = F t ≫ₐ e.hom

class MatchingLaw : Prop where
  exists_matches {n : Type} [Fintype n] {C : Ac.{0}} {T : Target C}
      (hT : T.Effective) {X : C} [Algebra K0 (Mor X X)]
      (hs : ∀ c, T.scalar c X = algebraMap K0 _ c)
      {F : (n → ℤ) → P → Mor X X} (h : Coordinates F) :
    ∃ (A : Diagram n C) (e : IsoA X (A 0)), IsPencil T Set.univ A ∧
      ∀ p, p ≠ 0 → Matches A e (vp p) (F p)

class RatioLaws : Prop where
  natural {n : Type} [Fintype n] {C : Ac.{0}} {T : Target C} {A : Diagram n C}
      (h : IsPencil T Set.univ A) {p} (hd : Denominators A p) (s : P) :
    A.Natural A Set.univ (ratio A p s)
  polynomial {n : Type} [Fintype n] {C : Ac.{0}} {T : Target C} {A : Diagram n C}
      (h : IsPencil T Set.univ A) {ι : Type} [Fintype ι] {p : ι → n → P}
      (hp : LinearIndependent P p) (hd : ∀ i, Denominators A (p i))
      {W V} (d : ι → ℕ) (hw : V-W = ∑ i, d i • Width.sq (p i)) :
    (A.act W V (∏ i, thetaAlong (p i) 0 ^ d i)).IsIso ∧
    ∀ (S : Subring (Mor (A W) (A W))), (∀ c, T.scalar c (A W) ∈ S) →
      (∀ i s, ratio A (p i) s W ∈ S) →
        ∀ a : Division.Arrow W V, ∃ r ∈ S,
          A.map a = r ≫ₐ A.act W V (∏ i, thetaAlong (p i) 0 ^ d i)
  axis_reconstruction {n : Type} [Fintype n] [DecidableEq n] {C : Ac.{0}} {T : Target C}
      (hT : T.Effective) {A B : Diagram n C}
      (hA : IsPencil T Set.univ A) (hB : IsPencil T Set.univ B)
      (ha : ∀ i, Denominators A (Pi.single i 1))
      (hb : ∀ i, Denominators B (Pi.single i 1))
      (f : Mor (A 0) (B 0))
      (hf : ∀ i t, ratio A (Pi.single i 1) t 0 ≫ₐ f =
        f ≫ₐ ratio B (Pi.single i 1) t 0) :
    ∃! g, A.Natural B Set.univ g ∧ g 0 = f

end OAI.NumberTheory.Langlands.ED.Code
