module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Path

/-!
# Full path presentations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open Common TruncPath Plate CategoryTheory
open scoped Common.Analytic TensorProduct

/-- Path presentation in realizations, at specified depth. Distinct endpoints.
Here `t` need not be surjective. -/
structure Ticket (U : Cord meshQ) (p : U.space →ₗ[ℚ] ℚ) (d : ℕ) where
  X : QP ℚ
  [curve : X.AffCurve]
  x : X.Seat
  y : X.Seat
  apart : x ≠ y
  t : (X.pathQ d x y).space →ₗ[ℚ] U.space
  hom : (X.pathQ d x y).HomQ U t
  lift (z) : p (t z) = aug z

attribute [instance] Ticket.curve

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
