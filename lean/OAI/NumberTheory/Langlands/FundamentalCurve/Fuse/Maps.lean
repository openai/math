module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Quot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tensor

/-!
# Maps for thin fusion quotients

`Q A B D X u v` is the quotient of `B.T v ⊗ A.S X u` by the jet.
Need v broad for D, u arbitrary. Both radices act; restriction
and crossing on X. For B-slot Z containing X + D with margin:
`mix` from B-slot tensor A-slot; and `tr` transition from
B's analogous quotient (parameter E instead of D).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}


open Classical in
/-- Descend along an arrow (used for epimorphisms). -/
def desc {C : Ac} {X Y Z : C} (p : Mor X Y) (f : Mor X Z) : Mor Y Z :=
  if h : ∃ g, p ≫ₐ g = f then h.choose else 0

variable (A B : Tape P L) (D : Box L)

def res (X Y : Box L) (u v : ℝ) :
    Mor (Q A B D X u v).obj (Q A B D Y u v).obj :=
  desc (q A B D X u v) ((B.T v).obj ◁ₐ A.res X Y u ≫ₐ q A B D Y u v)

def cross (p : Nat.Primes) (X Y : Box L) (u v a b : ℝ) :
    Mor (P.reduce p a b (Q A B D X u v).obj) (P.reduce p a b (Q A B D Y u v).obj) :=
  desc ((P.reduce p a b).map (q A B D X u v))
    ((A.amplify (B.T v)).cross p X Y u a b ≫ₐ (P.reduce p a b).map (q A B D Y u v))


def radA (p : Nat.Primes) (X : Box L) (u u' v : ℝ) :
    Mor (Q A B D X u v).obj (Q A B D X u' v).obj :=
  desc (q A B D X u v) ((B.T v).obj ◁ₐ A.radS p X u u' ≫ₐ q A B D X u' v)

def radB (p : Nat.Primes) (X : Box L) (u v v' : ℝ) :
    Mor (Q A B D X u v).obj (Q A B D X u v').obj :=
  desc (q A B D X u v) (B.radT p v v' ▷ₐ (A.S X u).obj ≫ₐ q A B D X u v')

/-- Candidate for mix when v broad even for Z. -/
def mixWide (X Z : Box L) (u v : ℝ) :
    Mor ((B.S Z v).obj ⊗ₒ (A.S X u).obj) (Q A B D X u v).obj :=
  desc (B.ev Z v ▷ₐ (A.S X u).obj) (q A B D X u v)

def MixSpec (X Z : Box L) (u v : ℝ)
    (g : Mor ((B.S Z v).obj ⊗ₒ (A.S X u).obj) (Q A B D X u v).obj) : Prop :=
  ∀ p ⦃w⦄, v ≤ w → Z.mass < w →
    g ≫ₐ radB A B D p X u v w = B.radS p Z v w ▷ₐ (A.S X u).obj ≫ₐ mixWide A B D X Z u w

open Classical in
def mix (X Z : Box L) (u v : ℝ) :
    Mor ((B.S Z v).obj ⊗ₒ (A.S X u).obj) (Q A B D X u v).obj :=
  if h : ∃ g, MixSpec A B D X Z u v g then h.choose else 0


def tr (E X Z : Box L) (u v : ℝ) :
    Mor (Q B A E Z v u).obj (Q A B D X u v).obj :=
  desc (q B A E Z v u)
    ((tBraid ..).hom ≫ₐ (B.S Z v).obj ◁ₐ A.ev X u ≫ₐ mix A B D X Z u v)

abbrev qG (X : Box L) (u v : ℝ) :=
  (sheet A B X u v).map (Q A B D X u v)
    (q A B D X u v)

abbrev resG (X Y : Box L) (u v : ℝ) :=
  (Q A B D X u v).map (Q A B D Y u v)
    (res A B D X Y u v)

abbrev radAG (p : Nat.Primes) (X : Box L) (u u' v : ℝ) :=
  (Q A B D X u v).map (Q A B D X u' v)
    (radA A B D p X u u' v)

abbrev radBG (p : Nat.Primes) (X : Box L) (u v v' : ℝ) :=
  (Q A B D X u v).map (Q A B D X u v')
    (radB A B D p X u v v')

abbrev mixG (X Z : Box L) (u v : ℝ) :=
  ((B.S Z v).tensor (A.S X u)).map (Q A B D X u v)
    (mix A B D X Z u v)

abbrev trG (E X Z : Box L) (u v : ℝ) :=
  (Q B A E Z v u).map (Q A B D X u v)
    (tr A B D E X Z u v)

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
