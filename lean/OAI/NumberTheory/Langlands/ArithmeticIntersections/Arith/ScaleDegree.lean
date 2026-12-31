module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import Mathlib.Data.EReal.Inv
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.DegreeAlgebra

/-!
# Degree under rescaling; coherence, density, trimming
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac NNReal

variable {R : Arith} (c : {x : ℝ // 0 < x}) (A B : R.Bundle)

def scaleE : EReal ≃o EReal :=
  OrderIso.ofHomInv
    ⟨(↑(c : ℝ) * ·), fun _ _ h =>
      mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr c.property.le)⟩
    ⟨(↑((c : ℝ)⁻¹) * ·), fun _ _ h =>
      mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr c.property.le))⟩
    (by
      ext x; change ↑(c : ℝ) * (↑((c : ℝ)⁻¹) * x) = x
      rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ c.property.ne', EReal.coe_one, one_mul])
    (by
      ext x; change ↑((c : ℝ)⁻¹) * (↑(c : ℝ) * x) = x
      rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ c.property.ne', EReal.coe_one, one_mul])

theorem scaleE_apply (x : EReal) : scaleE c x = ↑(c : ℝ) * x := rfl

abbrev scaleNN : ℝ≥0 := ⟨c, c.property.le⟩

namespace Bundle

theorem scale_d (X : A.Cut) :
    (A.scale c).d X = ↑(c : ℝ) * A.d X := by
  erw [d, d, ← scaleE_apply, OrderIso.map_iSup]
  refine iSup_congr fun U => ?_
  rw [OrderIso.map_iSup]
  exact iSup_congr fun _ => EReal.coe_mul ..

@[simp] theorem scale_rational (X : A.Cut) :
    (A.scale c).Rational X ↔ A.Rational X := Iff.rfl

@[simp] theorem scale_visible (X : A.Cut) :
    (A.scale c).Visible X ↔ A.Visible X := Iff.rfl

theorem scale_unit : R.unit.scale c = (R.scale c).unit := rfl

theorem scale_tensor :
    (A.tensor B).scale c = (A.scale c).tensor (B.scale c) := rfl

@[simp] theorem scale_neutral : (A.scale c).Neutral ↔ A.Neutral := by
  have h (X : A.Cut) : (A.scale c).d X ≤ 0 ↔ A.d X ≤ 0 := by
    simpa only [scale_d, scaleE_apply, mul_zero] using
      ((scaleE c).le_iff_le (x := A.d X) (y := 0))
  constructor
  · intro n
    exact ⟨(mul_eq_zero.mp n.deg).resolve_left c.property.ne', fun X => (h X).mp (n.nonpos X)⟩
  · intro n
    exact ⟨by rw [scale_deg, n.deg, mul_zero], fun X => (h X).mpr (n.nonpos X)⟩

private theorem scale_degree' [Coherent R] :
    (A.scale c).d = (scaleNN c • A.degree).toFun :=
  funext fun X => (A.scale_d c X).trans (Degree.smul_apply A.degree X (scaleNN c)).symm

/-- Induction on bundles of a scaled arithmetic. -/
@[elab_as_elim]
theorem scale_induct {c} {motive : (R.scale c).Bundle → Prop}
    (X : (R.scale c).Bundle) (scale : ∀ A : R.Bundle, motive (A.scale c)) :
    motive X :=
  scale X.unscale

end Bundle

instance [Coherent R] : Coherent (R.scale c) where
  toLengthComplete := inferInstanceAs (LengthComplete R.G)
  bounded A := by
    cases A using Bundle.scale_induct with
    | scale A =>
      rw [A.scale_degree']
      exact (scaleNN c • A.degree).bounded
  usc A := by
    cases A using Bundle.scale_induct with
    | scale A =>
      rw [A.scale_degree']
      exact (scaleNN c • A.degree).usc

theorem Bundle.scale_degree [Coherent R] :
    (A.scale c).degree = scaleNN c • A.degree :=
  Degree.ext (congrFun (A.scale_degree' c))

instance [Trimmed R] : Trimmed (R.scale c) where
  generated P :=
    let ⟨A, X, p, hp⟩ := Trimmed.generated (R := R) P
    ⟨A.scale c, X, p, hp⟩

instance [IsDense R] : IsDense (R.scale c) where
  dense A := IsDense.dense A.unscale

instance [NeutralTensor R] : NeutralTensor (R.scale c) where
  unit := (Bundle.scale_neutral c R.unit).mpr NeutralTensor.unit
  tensor {A B} h k :=
    ((A.unscale.tensor B.unscale).scale_neutral c).mpr
      (NeutralTensor.tensor ((A.unscale.scale_neutral c).mp h) ((B.unscale.scale_neutral c).mp k))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
