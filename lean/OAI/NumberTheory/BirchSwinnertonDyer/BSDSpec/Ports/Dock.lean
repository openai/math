module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Board
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Entire propagators for the specification of analytic recurrences

This describes a category of matrices of entire functions. A matrix
is indexed by two families of coordinates with depth labels; each
coordinate carries its own Banach object. Every matrix satisfies growth
bounds in terms of depth. Conversely we want **all** matrices satisfying
such bounds to be present (for semantic clarity, e.g. uniqueness).

Rather than depend on the large formalization proving that sums converge,
composition respects bounds etc., the statement takes the category as
data with explicit axioms on its coordinates. The coefficients
of each function (about 0) determine the entire presentation. We also
have evaluation via the power series.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSDSpec.Ports
open Laurent


/-- Coordinates of a depth-graded family. -/
structure ArrayPin {P : Plaza} {L : Alphabet P} (B : Board L ℂ) where
  ι : Type
  depth : ι → ℤ
  slot : ι → B.C

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ}

/-- Within finite absolute depth: finitely many coordinates;
logarithmic count grows polylogarithmically. -/
def ArrayPin.Small (X : ArrayPin B) : Prop :=
  (∀ n : ℕ, Finite {x : X.ι // (X.depth x).natAbs ≤ n}) ∧
  SlowOver (fun n : ℕ => lg n)
    (fun n => Nat.card {x : X.ι // (X.depth x).natAbs ≤ n})

/-- Propagation penalty. `x` input depth, `y` output depth;
`a ≤ b` left and right delays; `K > 0` rate budget. -/
def charge (a b K x y : ℝ) : ℝ :=
  -(max (x - max (Real.exp (-a) * y) (Real.exp (-b) * y)) 0 / K)

/-- Matrix propagation estimate. At each fixed radius (log radius `r`)
we test **all** entries and coefficients jointly, with penalty read
from their respective pair of depths. In particular this includes
entireness bounds at each fixed entry. -/
def Grows (X Y : ArrayPin B)
    (M : ∀ y x, ℕ → (X.slot x ⟶ Y.slot y)) (a b K : ℝ) : Prop :=
  a ≤ b ∧ 0 < K ∧
  ∀ r : ℝ, B.Weigh
    (fun i : X.ι × Y.ι × ℕ => lg (X.depth i.1) + lg (Y.depth i.2.1) + lg i.2.2)
    (fun i => charge a b K (X.depth i.1) (Y.depth i.2.1) - r * i.2.2)
    (fun i => M i.2.1 i.1 i.2.2)

/-- Presentation of the category. All operations are given by
coefficients (`entry`); also we can package a coefficient itself
as a constant matrix living in the category (`coeff`). -/
structure Dock {P : Plaza} {L : Alphabet P} (B : Board L ℂ) where
  Obj : Type 1
  [cat : LargeCategory Obj]
  [preadd : Preadditive Obj]
  [linear : Linear ℂ Obj]
  record : Obj → ArrayPin B
  entry {X Y : Obj} (f : X ⟶ Y) (y x) (n : ℕ) : (record X).slot x ⟶ (record Y).slot y
  coeff {X Y : Obj} (f : X ⟶ Y) (n : ℕ) : X ⟶ Y
  eval {X Y : Obj} (f : X ⟶ Y) (y x) (z : ℂ) : (record X).slot x ⟶ (record Y).slot y
  record_injective : Function.Injective record
  small (X) : (record X).Small
  onto (X : ArrayPin B) (h : X.Small) : ∃ Y, record Y = X
  entry_ext {X Y : Obj} (f g : X ⟶ Y)
    (h : ∀ y x n, entry f y x n = entry g y x n) : f = g
  grows {X Y : Obj} (f : X ⟶ Y) :
    ∃ a b K, Grows (record X) (record Y) (entry f) a b K
  full (X Y : Obj) (M : ∀ y x, ℕ → ((record X).slot x ⟶ (record Y).slot y))
    (a b K) (h : Grows (record X) (record Y) M a b K) :
    ∃ f : X ⟶ Y, entry f = M
  entry_one (X) (x) : entry (𝟙 X) x x 0 = 𝟙 _
  entry_away (X) (y x n) (h : x ≠ y ∨ n ≠ 0) : entry (𝟙 X) y x n = 0
  entry_comp {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) (z x n) :
    HasSum (fun y => ∑ p ∈ Finset.antidiagonal n,
      entry f y x p.1 ≫ entry g z y p.2) (entry (f ≫ g) z x n)
  entry_add {X Y : Obj} (f g : X ⟶ Y) (y x n) :
    entry (f + g) y x n = entry f y x n + entry g y x n
  entry_smul {X Y : Obj} (c : ℂ) (f : X ⟶ Y) (y x n) :
    entry (c • f) y x n = c • entry f y x n
  entry_coeff {X Y : Obj} (f : X ⟶ Y) (n y x k) :
    entry (coeff f n) y x k = if k = 0 then entry f y x n else 0
  sum_eval {X Y : Obj} (f : X ⟶ Y) (y x) (z : ℂ) :
    HasSum (fun n => (z ^ n) • entry f y x n) (eval f y x z)

attribute [instance] Dock.cat Dock.preadd Dock.linear

namespace Dock

variable (D : Dock B)

abbrev ι (X : D.Obj) := (D.record X).ι
abbrev depth (X : D.Obj) := (D.record X).depth
abbrev slot (X : D.Obj) := (D.record X).slot

def Constant {X Y : D.Obj} (f : X ⟶ Y) : Prop :=
  D.coeff f 0 = f

end Dock
end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
