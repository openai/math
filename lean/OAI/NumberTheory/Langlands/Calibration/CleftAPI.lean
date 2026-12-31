module

public import OAI.NumberTheory.Langlands.Calibration.Region
public import OAI.NumberTheory.Langlands.Calibration.SwayAPI

/-!
# One binary gluing step for local probes

Two rounds of cutting and splitting are used —
one to obtain a probe via an ultrafilter limit, then one to obtain the
Euler identity via the now-known probe property.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Calibration

open Price

variable {C : TriCat.{0}} {A : Ac.{0}} [Tensor A] {S : ActionA C.ac A}

/-- Buffer against one price cut; robust version (for nearby prices too). -/
structure Pad (P : Price C) (r s : Region S) : Prop where
  le : r ≤ s
  cut {Q : Price C} {a X Y Z} : P.Disp Q (1/8) → Q.IsCut a X Y Z → r Y → s X ∧ s Z

/-- Narrow objects in one region subdivide into left- and right-supported
objects in the next. -/
structure Cleave (P : Price C) (l t r s : Region S) : Prop where
  le : r ≤ s
  narrow {X p} : P.Ioc p (p + 1/100) X → r X →
    ∃ K J, C.ext K X J ∧ s K ∧ s J ∧ l K ∧ t J ∧
      P.Ioc (p - 1/10) (p + 1/10) K ∧ P.Ioc (p - 1/10) (p + 1/10) J

structure Sway.Covers (D : Sway S) (l t r : Region S) : Prop where
  joint {X} : r X → l (D.J.func.obj X) ∧ t (D.J.func.obj X)
  left {X} : r X → l (D.L.func.obj X)
  right {X} : r X → t (D.R.func.obj X)
  tail_left {X} : r X → l X → l (D.tail X)
  tail_right {X} : r X → t X → t (D.tail X)

def SwaysOn (P : Price C) (l t r : Region S) : Prop :=
  ∀ d : ℝ, ∃ D : Sway S, D.Covers l t r ∧
    ∀ a X, r X → P.Low a X → P.Low (a - d) (D.tail X)

/-- Buffered splitting geometry for the binary step. -/
def Split (P : Price C) (r l t : Region S) : Prop :=
  ∃ s u v z, Pad P r s ∧ Cleave P l t s u ∧ Pad P u v ∧ Cleave P l t v z ∧
    SwaysOn P l t z

variable [Abel A] [Measured A]

/-- A broad probe on a region with Euler identity there. Support and
bound stated globally for convenience (we can just extend by zero). -/
structure Middle (P : Price C) (r : Region S) (Q : Price C) (q : ℝ) (w : C → ℝ) : Prop where
  gains : r.Gains w
  supported : Supported P w (q - 1/5) (q + 1 + 1/5)
  bound : Bound P w 4
  euler (X : C) : r X → chi w X = turnIm q (Q.Z X)

class CleftAPI (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop where
  step {C : TriCat.{0}} {S : ActionA C.ac A} {P Q : Price C} {r l t : Region S} {q : ℝ} :
    Regular S → P.Close Q (1/16) → Split P r l t →
    l.Gains (Q.r q) → t.Gains (Q.r q) → ∃ w, Middle P r Q q w

end OAI.NumberTheory.Langlands.Calibration
