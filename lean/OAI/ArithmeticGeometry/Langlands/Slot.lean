module

public import OAI.NumberTheory.Langlands.Price.MassDef
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Width slots and box estimates

An abstraction shared between the probe theorem (`windows:boxerror` etc.)
and the contact operations, trees and sweeps (papers 4, 5).

A **slot** just records
* an active category with a family of prices for the variable slot,
* the category of coefficients, with one price,
* test functors from the former into the latter, keyed by an arbitrary
  set with a width function (e.g. the rational labels themselves).

Box estimates mean the coefficient prices and active prices control one
another with certain geometric losses, in the sense of bounds on phases
and tails. In particular for a lower bound, evaluation has small loss
far enough right of the center -Re z, and recovery has small loss far
enough left. For an upper bound the sides are reversed. This core file
states the estimates.

Many applications need boxes uniformly along a network of slots,
which may have different categories and prices. To facilitate this we
ask for **budget tables**, shared cost bounds. No continuity, compactness
or particular rate of growth assumed.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open CategoryTheory UpperHalfPlane

/-- A variable slot with active and coefficient category, prices,
and evaluation functors. -/
structure Slot {T : Type} (w : T → ℝ) where
  Act : TriCat.{0}
  P : ℍ → Price Act
  Coef : TriCat.{0}
  Q : Price Coef
  Γ : T → Act ⥤ Coef

namespace Slot

/-- Rational-width slot, e.g. on an infinite probe. -/
abbrev RatSlot := Slot ((↑) : ℚ → ℝ)

/-- Angle from the center of the parameter to a test width. -/
def angle (z : ℍ) (t : ℝ) : ℝ := Complex.arg (t + (z : ℂ)) / Real.pi

/-- Recovery-cost table. Arguments: recovery price, center of testing
box, allowed box radius, allowed positive phase slack. -/
structure Table where
  recover : ℍ → ℝ → ℝ → ℝ → ℝ
  recover_pos : ∀ z x r δ, 0 < recover z x r δ

/-- Extended budget table with mass bounds for a whole test range and
for price change. -/
structure Rates extends Table where
  eval : ℍ → ℝ → ℝ
  move : ℍ → ℍ → ℝ
  eval_pos : ∀ z r, 0 < eval z r
  move_pos : ∀ z z', 0 < move z z'

variable {T : Type} {w : T → ℝ}

/-- Basic rules for evaluation and recovery. For recovery in
each direction one finite set of tests must work for all objects
and all phase thresholds. -/
structure Boxes (X : Slot w) (d : ℕ) (b : Table) : Prop where
  exact (t) : TriCat.Exact (X.Γ t)
  eval_ge {z p A} (t) : (X.P z).Ge p A →
    X.Q.Ge (p - d * angle z (w t)) ((X.Γ t).obj A)
  eval_low {z p A} (t) : (X.P z).Low p A →
    X.Q.Low (p + d * (1 - angle z (w t))) ((X.Γ t).obj A)
  eval_cost (z t) : ∃ C : ℝ, 0 < C ∧
    ∀ A, X.Q.mass ((X.Γ t).obj A) ≤ C * (X.P z).mass A
  recover_lower (z x) {r δ} : 0 < r → 0 < δ →
    ∃ s : Finset T, (∀ t ∈ s, |w t - x| < r) ∧
      ∀ A p {e}, 0 ≤ e →
        (∀ t ∈ s, X.Q.mass (X.Q.lower p ((X.Γ t).obj A)) ≤ e) →
        (X.P z).mass ((X.P z).lower (p - (d * (1 - angle z x) + δ)) A) ≤ b.recover z x r δ * e
  recover_upper (z x) {r δ} : 0 < r → 0 < δ →
    ∃ s : Finset T, (∀ t ∈ s, |w t - x| < r) ∧
      ∀ A p {e}, 0 ≤ e →
        (∀ t ∈ s, X.Q.mass (X.Q.upper p ((X.Γ t).obj A)) ≤ e) →
        (X.P z).mass ((X.P z).upper (p + (d * angle z x + δ)) A) ≤ b.recover z x r δ * e

/-- Box rules with uniform evaluation costs. -/
structure Budget (X : Slot w) (d : ℕ) (b : Rates) : Prop extends Boxes X d b.toTable where
  eval (z) {t R} : |w t| ≤ R →
    ∀ A, X.Q.mass ((X.Γ t).obj A) ≤ b.eval z R * (X.P z).mass A
  move (z z' A) : (X.P z').mass A ≤ b.move z z' * (X.P z).mass A

end Slot
end OAI.ArithmeticGeometry.Langlands
