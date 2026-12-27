module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Real period written explicitly
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic

open MeasureTheory

/-- Discriminant of the Weierstrass equation as a quadratic in y. -/
def radicand (E : WeierstrassCurve ℚ) (x : ℝ) : ℝ :=
  let W := E.baseChange ℝ
  (W.a₁*x + W.a₃)^2 + 4*(x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)

/-- The real period is the integral of the absolute invariant differential
`dx / (2y + a₁x + a₃)` over all real points. In x coordinates: integrate
on the positive-radicand set and count both sheets, so `2 / √radicand`.
This ignores finitely many points (infinity, vertical tangents). We state
this in the same setting (minimal equation) as our strong BSD formula. -/
def PeriodIntegral : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → Minimal E →
    IntegrableOn (fun x => 2 / Real.sqrt (radicand E x)) {x | 0 < radicand E x} ∧
    ∀ Ω : ℝ, IsPeriod E Ω ↔ Ω = ∫ x in {x | 0 < radicand E x}, 2 / Real.sqrt (radicand E x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic
