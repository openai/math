module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Reader

/-! # Explicit cubical cup-product -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Reader

namespace Cubical

/-!
On an interval the diagonal is modeled by the stair
`[0]⊗[0,1] + [0,1]⊗[1]`. On an n-box, take the product and permute
into (left factors)⊗(right factors) with Koszul signs.
We recursively evaluate this Serre diagonal on any pairing
of cubes. Peel off the first coordinate; using the first
summand of the stair contributes a sign for commuting the
right-hand interval past the remaining left-hand coordinates.
-/

variable {X K : Type}

abbrev Plan (X K : Type) := (p q : ℕ) → (Box p → X) → (Box q → X) → K

open scoped unitInterval

def prism {n : ℕ} (a : Box n → I → X) (t : Box (n+1)) : X :=
  a (Fin.tail t) (t 0)

variable [CommRing K]

def step (F : Plan X K) : Plan (I → X) K :=
  fun p q a b =>
    F (p+1) q (prism a) (fun t => b t 1) +
    ((-1:ℤ)^p) • F p (q+1) (fun t => a t 0) (prism b)

def diag {X : Type} (F : Plan X K) : (n : ℕ) → (Box n → X) → K
  | 0, c => F 0 0 c c
  | n+1, c => diag (step F) n (fun t s => c (Fin.cons s t))

end Cubical

variable {j : Qbar →+* ℂ} {K : Type} [CommRing K]

/-- A cup operation with the standard formula. -/
def CalibratedCup (S : Singular j K)
    (mul : ∀ X, (S.T.obj X).A → (S.T.obj X).A → (S.T.obj X).A) : Prop :=
  ∀ X b x y c, X.val.SmoothCube j c →
    S.eval X b (mul X x y) c =
      Cubical.diag (fun i k u v => S.eval X i x u * S.eval X k y v) b c

/-- Chosen operations on cochains, in particular a calibrated cup.
Equations on all smooth cubes determine these operations exactly. -/
structure Cup (S : Singular j K) where
  cnst (X : Site) : K → (S.T.obj X).A
  mul (X : Site) : (S.T.obj X).A → (S.T.obj X).A → (S.T.obj X).A
  value (X b a c) : X.val.SmoothCube j c →
    S.eval X b (cnst X a) c = if b = 0 then a else 0
  calibration : CalibratedCup S mul

/-- Iterated cup, multiplying on the left. -/
def Cup.pow {S : Singular j K} (C : Cup S) (X : Site) (a : (S.T.obj X).A) :
    ℕ → (S.T.obj X).A
  | 0 => C.cnst X 1
  | n+1 => C.mul X a (C.pow X a n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Reader
