module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Meridian
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PrincipalOpen
public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift

/-!
# A rank-two Legendre coefficient for taking symmetric powers
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Filter

/-- Two shifts which, in some basis, are an elementary unipotent and
a matrix not preserving the fixed line. -/
def HasTransverseShifts {H : Hall} (V : ArithmeticSystem 2 H (Fin 2)) : Prop :=
  ∃ (g : GL (Fin 2) ℂ),
    (∃ s t e, (g⁻¹).val * (V.shift s t e).val.map (algebraMap ℚ ℂ) * g.val =
      !![1,1; 0,1]) ∧
    ∃ s t e, ((g⁻¹).val * (V.shift s t e).val.map (algebraMap ℚ ℂ) * g.val) 1 0 ≠ 0

namespace LegendreFamily

variable (E : IntermediateField ℚ ℂ)

open MvPolynomial in
/-- The line with 0, ±1 removed. -/
def line : Plain E Unit where
  poly := X () * (X ()^2 - 1)
  ne := by
    -- As in Legendre.Geometry
    intro h
    have := congrArg (eval (fun _ => 2)) h
    norm_num at this

lemma good_iff (x : Unit → ℂ) :
    x ∈ (line E).good ↔ x () ≠ 0 ∧ x () ^ 2 ≠ 1 := by
  change (line E).eval x ≠ 0 ↔ _
  simp [line, Plain.eval, sub_eq_zero]

lemma defined_iff (S : Hall) (le : E ≤ S.E) (x : Unit → S.A) :
    (line E).Defined S le x ↔ IsUnit (x () * (x ()^2 - 1)) := by
  simp [line, Plain.Defined]

variable {E} [FiniteDimensional ℚ E]

abbrev coord (s : (line E).H.Mark) : ℂ := (line E).H.eval s ((line E).X ())

/-- Corrected finite frame multiplies the original frame by diag(1/b, b),
where b is the denominator coordinate of the homogeneous map. -/
def gauge {R : Type*} [CommRing R] : Rˣ →* GL (Fin 2) R :=
  gradeUnit ![-1,1]

structure Spec (V : Coeff (line E).H (Fin 2)) : Prop where
  good : V.Good
  weight : V.w = 1
  grade : V.grade = ![1,0]
  crossed : HasTransverseShifts V.toArithmeticSystem
  growth (a : ℂ → (line E).H.Mark) (x y : ℂ → ℂ) (b : ℂ → ℂˣ) :
    (∀ᶠ z in high, ContinuousAt a z) →
    AnalyticAt ℂ x 0 → AnalyticAt ℂ y 0 → x 0 ≠ 0 ∨ y 0 ≠ 0 →
    (∀ᶠ z in high, (b z).val = y (q z) ∧ coord (a z) = x (q z) / y (q z)) →
    Polylog (fun z => V.P (a z) * gauge (b z))

end LegendreFamily

def LegendreExistence : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E],
    ∃ V : Coeff (LegendreFamily.line E).H (Fin 2), LegendreFamily.Spec V

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
