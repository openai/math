module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods.Periods
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Calibrate
import Mathlib.Analysis.Complex.IsIntegral


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
noncomputable section

open BSDSpec.Periods BSD.Plate CategoryTheory AlgebraicGeometry
open scoped BSD.Common.Analytic

/-- Generators of the comparison field over algebraic numbers and π. -/
inductive PlatePeriod (b : ℕ) (z : ℂ) : Prop
| variety {R : Type} [CommRing R] (X : QP R) (s : R →+* Qbar) (n : ℕ)
    (h : X.Proj ∨ n ≤ 2*b - 2) (hz : (X.realizeN s n).Period z)
| relative {R : Type} [CommRing R] {Y X : QP R} (u : Y ⟶ X)
    [IsClosedImmersion u.hom.scheme.left] (s : R →+* Qbar) (n : ℕ)
    (h : n ≤ 2*b - 3) (hz : ((Dia.pair u).realizeN s n).Period z)
| mixed {V : Type} [AddCommGroup V] [Module ℚ V] (A : Rzn V) (h : A.Eligible)
    (hz : TatePeriod (V := V) A.D z)

/-- Comparison field, with parameter b ≥ 2. -/
def plateField (b : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {z | z ∈ alg ∨ z = Real.pi ∨ PlatePeriod b z}

variable {b : ℕ} {z : ℂ}

lemma alg_le_plateField (b : ℕ) : alg ≤ plateField b := by
  intro z hz
  apply IntermediateField.subset_adjoin
  exact .inl hz

lemma pi_mem_plateField (b : ℕ) : (Real.pi : ℂ) ∈ plateField b := by
  apply IntermediateField.subset_adjoin
  exact .inr (.inl rfl)

lemma PlatePeriod.mem (h : PlatePeriod b z) : z ∈ plateField b := by
  apply IntermediateField.subset_adjoin
  exact .inr (.inr h)

lemma tau_mem_plateField (b : ℕ) : tau ∈ plateField b :=
  (plateField b).mul_mem ((plateField b).mul_mem (ofNat_mem ..) (pi_mem_plateField b))
    (alg_le_plateField b (mem_alg.mpr (_root_.Complex.isIntegral_I ℚ).isAlgebraic))

lemma variety_twist_mem_plateField {R : Type} [CommRing R] (X : QP R) (s : R →+* Qbar)
    (n : ℕ) (h : X.Proj ∨ n ≤ 2*b - 2)
    (m : ℤ) (hz : ((X.realizeN s n).twist m).Period z) :
    z ∈ plateField b := by
  rw [← inv_mul_cancel_left₀ (zpow_ne_zero m tau_ne_zero) z]
  exact (plateField b).mul_mem ((plateField b).inv_mem (zpow_mem (tau_mem_plateField b) m))
    (PlatePeriod.variety X s n h hz.tau_mul).mem

theorem plateField_mono : Monotone plateField := by
  intro b c hbc
  refine IntermediateField.adjoin.mono ℚ _ _ ?_
  rintro z (h|h|h)
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ?_)
    cases h with
    | variety X s n hn hz => exact .variety X s n (hn.imp_right (by omega)) hz
    | relative u s n hn hz => exact .relative u s n (by omega) hz
    | mixed A h hz => exact .mixed A h hz

/-- Smooth projective periods. -/
inductive PurePeriod (z : ℂ) : Prop
| variety {R : Type} [CommRing R] (X : QP R) (s : R →+* Qbar) (n : ℕ)
    (h : X.Proj) (hz : (X.realizeN s n).Period z)

/-- P8 comparison field. -/
def platePure : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {z | z ∈ alg ∨ PurePeriod z}

lemma alg_le_platePure : alg ≤ platePure := by
  intro z hz
  apply IntermediateField.subset_adjoin
  exact .inl hz

lemma PurePeriod.mem (h : PurePeriod z) : z ∈ platePure := by
  apply IntermediateField.subset_adjoin
  exact .inr h

theorem platePure_le_plateField (b : ℕ) : platePure ≤ plateField b := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z (h|⟨X,s,n,h,hz⟩)
  · exact alg_le_plateField b h
  · exact (PlatePeriod.variety X s n (.inl h) hz).mem

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
