module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Expand
public import OAI.NumberTheory.Langlands.Efficiency
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSides

/-!
# Tight images in Q

`F` takes an A-slot cut to its image in Q through the A-factor cylinder, on generic
or on window (`WF`). These maps expand rank by `m B D`.
"Tight" means equality, at every eligible B-width.
Main theorem (M-stable, version for P8): every `Fixed` cut is tight.

Rank convention in a window: degree (`rk`); equals length because of weight one.
Window tights also have equality measured at every evaluation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}


variable (A B : Tape P L) (D : Box L)

def F (X : Box L) (u v : ℝ) (U : (A.S X u).Cut) : (Q A B D X u v).Cut :=
  (qG A B D X u v).push ((tLeft (B.T v).gen).sub U)

def WF (p : Nat.Primes) (a b : ℝ) (X : Box L) (u v : ℝ)
    (U : Sb (P.reduce p a b (A.S X u).obj)) :
    Sb (P.reduce p a b (Q A B D X u v).obj) :=
  ((P.reduce p a b).map (q A B D X u v)).push
    ((P.place p).rgt a b (B.T v) (A.S X u) U)

def Tight (X : Box L) (u : ℝ) (U : (A.S X u).Cut) :=
  ∀ ⦃v⦄, D.mass < v → rk (F A B D X u v U) = m B D * rk U

def WTight (p : Nat.Primes) (a b : ℝ) (X : Box L) (u : ℝ)
    (U : Sb (P.reduce p a b (A.S X u).obj)) :=
  ∀ ⦃v⦄, D.mass < v → rk (WF A B D p a b X u v U) = m B D * rk U


abbrev ImageSquare {C : Ac} [Abel C] {X X' Y Y' : C}
    [Ranked (Sb X)] [Ranked (Sb X')] [Ranked (Sb Y)] [Ranked (Sb Y')]
    (s : ℝ) (f : Sb X → Sb Y) (g : Sb X' → Sb Y') (i : Mor X X') (j : Mor Y Y') :=
  ExpandSquare s f g i.push i.pull j.push j.pull

structure FaceLaws : Prop where
  exp (X u) {v} (hv : D.mass < v) : Expands (m B D) (F A B D X u v)
  restriction {X Y} (h : Y ≤ X) (u) {v} (hv : D.mass < v) :
    ImageSquare (m B D) (F A B D X u v) (F A B D Y u v)
      (A.resG X Y u) (resG A B D X Y u v)
  radix (p X) {u u' v} (hu : u ≤ u') (hv : D.mass < v) :
    ImageSquare (m B D) (F A B D X u v) (F A B D X u' v)
      (A.radSG p X u u') (radAG A B D p X u u' v)
  external (p) {X u U} (ht : Tight A B D X u U)
      {v v'} (hv : D.mass < v) (hle : v ≤ v') :
    (radBG A B D p X u v v').push (F A B D X u v U) = F A B D X u v' U


structure WindowFaceLaws (p : Nat.Primes) (a b : ℝ) : Prop where
  exp (X u) {v} (hv : D.mass < v) : Expands (m B D) (WF A B D p a b X u v)
  len_eval (e : (P.place p).Eval) {X u U} (ht : WTight A B D p a b X u U)
      {v} (hv : D.mass < v) :
    e.len (WF A B D p a b X u v U).obj = m B D * e.len U.obj
  sp_tight {X u U} (ht : Tight A B D X u U) :
    WTight A B D p a b X u (P.sp p a b (A.S X u) U)
  sp {X u U} (ht : Tight A B D X u U) {v} (hv : D.mass < v) :
    WF A B D p a b X u v (P.sp p a b (A.S X u) U) =
      P.sp p a b (Q A B D X u v) (F A B D X u v U)
  restriction {X Y} (h : Y ≤ X) (u) {v} (hv : D.mass < v) :
    ImageSquare (m B D) (WF A B D p a b X u v) (WF A B D p a b Y u v)
      ((P.reduce p a b).map (A.res X Y u)) ((P.reduce p a b).map (res A B D X Y u v))
  crossing {j X Y} (h : Cross p j X Y a b) (u) {v} (hv : D.mass < v) :
    ImageSquare (m B D) (WF A B D p a b X u v) (WF A B D p a b Y u v)
      (A.cross p X Y u a b) (cross A B D p X Y u v a b)
  radix (r X) {u u' v} (hu : u ≤ u') (hv : D.mass < v) :
    ImageSquare (m B D) (WF A B D p a b X u v) (WF A B D p a b X u' v)
      ((P.reduce p a b).map (A.radS r X u u'))
      ((P.reduce p a b).map (radA A B D r X u u' v))
  slide {c d} (hcd : c ≤ d) (X u) {v} (hv : D.mass < v) :
    ImageSquare (m B D) (WF A B D p a b X u v) (WF A B D p c d X u v)
      ((P.place p).slide a b c d (A.S X u).obj)
      ((P.place p).slide a b c d (Q A B D X u v).obj)
  external {r} (hne : p ≠ r) {X u U} (ht : WTight A B D p a b X u U)
      {v v'} (hv : D.mass < v) (hle : v ≤ v') :
    ((P.reduce p a b).map (radB A B D r X u v v')).push (WF A B D p a b X u v U) =
      WF A B D p a b X u v' U

class FaceAPI : Prop where
  generic {R : Arith} [Ambient R] [IsDense R] {P : PrimePlaces R} {L}
    {A B : Tape P L} : Ready A → Ready B → ∀ D, FaceLaws A B D
  window {R : Arith} [Ambient R] [IsDense R] {P : PrimePlaces R} {L}
    {A B : Tape P L} : Ready A → Ready B → ∀ D p {a b}, a ≤ b →
      WindowFaceLaws A B D p a b


class StabilityAPI : Prop where
  tight {R : Arith} [Ambient R] [IsDense R] {P : PrimePlaces R} {L}
      {A B : Tape P L} (hA : Ready A) (hB : Ready B) (D) {X u U}
      (h : A.Fixed X u U) :
    Tight A B D X u U

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
