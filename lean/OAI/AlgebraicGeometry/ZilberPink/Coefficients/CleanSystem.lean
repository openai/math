module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Meridian
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FullMonodromy
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PrincipalOpen

/-!
# Clean coefficients on the twice-punctured line
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Filter FlagGeneration.CurveDetection

namespace Clean

open MvPolynomial in
/-- The twice-punctured affine line (0 and c removed). -/
def line (E : IntermediateField ℚ ℂ) (c : ℚ) : Plain E Unit where
  poly := X () * (X () - C (c:E))
  ne := mul_ne_zero (X_ne_zero _) <| sub_ne_zero.mpr fun e => by
    simpa using congrArg totalDegree e

section

variable (E : IntermediateField ℚ ℂ) (c : ℚ)

lemma good_iff (x : Unit → ℂ) :
    x ∈ (line E c).good ↔ x () ≠ 0 ∧ x () ≠ c := by
  change (line E c).eval x ≠ 0 ↔ _
  simp [line, Plain.eval, sub_eq_zero]

lemma defined_iff (S : Hall) (le : E ≤ S.E) (x : Unit → S.A) :
    (line E c).Defined S le x ↔ IsUnit (x () * (x () - algebraMap ℚ S.A c)) := by
  rw [IsScalarTower.algebraMap_apply ℚ S.E S.A]
  simp [line, Plain.Defined]

end

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : ℚ}
  {N : ℕ} (V : Coeff (line E c).H (Fin N))

abbrev coord (s : (line E c).H.Mark) : ℂ := (line E c).H.eval s ((line E c).X ())

/-- Trivial quotient at the point b, in both realizations.
Natural in the arithmetic path from any Hall mapping to that point. -/
structure QuotientAt (b : ℚ) where
  dR : Matrix Unit (Fin N) E
  β (s : (line E c).H.Mark) (hs : coord s = b) : Matrix Unit (Fin N) ℚ
  nonzero (s hs) : β s hs ≠ 0
  ar (s t hs ht)
     (S : Hall) (f : Hom S (line E c).H)
     (_ : f.ψ ((line E c).X ()) = algebraMap ℚ S.A b) (x y : S.Pt)
     (ex : f.pt x = (line E c).H.loc s) (ey : f.pt y = (line E c).H.loc t) (r : S.Route x y) :
    (β t ht).map (algebraMap ℚ ℚ_[2]) * (V.tr s t (f.send ex ey r)).val =
      (β s hs).map (algebraMap ℚ ℚ_[2])
  cmp (s hs) :
    (β s hs).map (algebraMap ℚ ℂ) * (V.P s).val = dR.map (algebraMap E ℂ)

structure Spec (b : ℚ) : Prop where
  c_ne : c ≠ 0
  b_ne : b ≠ 0
  ne : b ≠ c
  good : V.Good
  weight : V.w = 0
  grade : V.grade = 0
  rich : Rich V.toArithmeticSystem
  quotientAt : Nonempty (QuotientAt V b)
  finite (a M) (x : ℂ → ℂ) :
    Meridian V.toArithmeticSystem a M →
    AnalyticAt ℂ x 0 → (x 0 = 0 ∨ x 0 = c) → deriv x 0 ≠ 0 →
    (∀ᶠ z in high, coord (a z) = x (q z)) →
    IsUnit (M.val - 1)
  infinity (a M) (x : ℂ → ℂ) :
    Meridian V.toArithmeticSystem a M →
    AnalyticAt ℂ x 0 → x 0 = 0 → deriv x 0 ≠ 0 →
    (∀ᶠ z in high, coord (a z) = (x (q z))⁻¹) →
    M.val ^ N = -1

end Clean

def CleanExistence : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] (N : ℕ), 4 ≤ N → Even N →
    ∃ (c b : ℚ) (V : Coeff (Clean.line E c).H (Fin N)), Clean.Spec V b

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
