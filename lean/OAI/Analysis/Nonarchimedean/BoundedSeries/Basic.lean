module

public import OAI.Analysis.Nonarchimedean.MvBoundedSeries.Map

/-!
# Bounded power series in one variable

The coefficient indexed by a natural number is a bounded linear function of
the series. Applying a contractive ring map to all coefficients is contractive
for the supremum norm.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Nonarchimedean

/-- Bounded power series in one variable, with the supremum norm on coefficients. -/
abbrev BoundedSeries (R : Type*) [NormedCommRing R] [IsUltrametricDist R] :=
  MvBoundedSeries Unit R

namespace BoundedSeries

/-! ## Series and coefficients -/

section

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R]

/-- PowerSeries view (also definitional via `.toSeries`). -/
def toPowerSeries : BoundedSeries R →+* PowerSeries R := MvBoundedSeries.toSeriesHom

theorem toPowerSeries_injective :
    Function.Injective (toPowerSeries : BoundedSeries R →+* PowerSeries R) :=
  MvBoundedSeries.toSeries_injective

/-- Evaluate a coefficient as a continuous linear function of the series. -/
def coeff (n : ℕ) : BoundedSeries R →L[R] R :=
  MvBoundedSeries.coeff (Finsupp.single () n)

theorem coeff_def (n : ℕ) :
    (coeff n : BoundedSeries R →L[R] R) = MvBoundedSeries.coeff (Finsupp.single () n) := rfl

@[simp] theorem coeff_toPowerSeries (f : BoundedSeries R) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries f) = coeff n f := rfl

/-- Univariate extensionality (the `ext` tactic uses multivariate). -/
theorem ext {f g : BoundedSeries R} (h : ∀ n, coeff n f = coeff n g) : f = g :=
  toPowerSeries_injective (PowerSeries.ext h)

def ofPowerSeries (f : PowerSeries R)
    (hf : ∃ c, ∀ n, ‖PowerSeries.coeff n f‖ ≤ c) : BoundedSeries R :=
  ⟨f, by
    obtain ⟨c, hc⟩ := hf
    exact ⟨c, (Finsupp.uniqueEquiv (M := ℕ) ()).symm.forall_congr_right.mp hc⟩⟩

@[simp] theorem toPowerSeries_ofPowerSeries (f : PowerSeries R) (hf) :
    toPowerSeries (ofPowerSeries f hf) = f := rfl

@[simp] theorem coeff_ofPowerSeries (f : PowerSeries R) (hf) (n : ℕ) :
    coeff n (ofPowerSeries f hf) = PowerSeries.coeff n f := rfl

/-- A bounded sequence defines a bounded power series. -/
def ofCoeff (f : ℕ → R) (hf : ∃ c, ∀ n, ‖f n‖ ≤ c) : BoundedSeries R :=
  ofPowerSeries (PowerSeries.mk f) (by simpa)

@[simp] theorem coeff_ofCoeff (f : ℕ → R) (hf) (n) :
    coeff n (ofCoeff f hf) = f n := PowerSeries.coeff_mk ..

@[simp] theorem toPowerSeries_ofCoeff (f : ℕ → R) (hf) :
    toPowerSeries (ofCoeff f hf) = PowerSeries.mk f := rfl

theorem norm_coeff_le (f : BoundedSeries R) (n : ℕ) :
    ‖coeff n f‖ ≤ ‖f‖ := MvBoundedSeries.norm_coeff_le f (Finsupp.single () n)

theorem norm_le_iff {f : BoundedSeries R} {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ n, ‖coeff n f‖ ≤ c := by
  rw [MvBoundedSeries.norm_le_iff, ← (Finsupp.uniqueEquiv (M := ℕ) ()).symm.forall_congr_right]
  rfl

theorem coeff_mul (n : ℕ) (f g : BoundedSeries R) :
    coeff n (f * g) = ∑ p ∈ Finset.antidiagonal n, coeff p.1 f * coeff p.2 g :=
  PowerSeries.coeff_mul n _ _

@[simp] theorem coeff_smul {A : Type*} [CommSemiring A] [Algebra A R]
    (n : ℕ) (a : A) (f : BoundedSeries R) :
    coeff n (a • f) = a • coeff n f := rfl

def monomial (n : ℕ) : R →ₗ[R] BoundedSeries R :=
  MvBoundedSeries.monomial (Finsupp.single () n)

@[simp] theorem toPowerSeries_monomial (n : ℕ) (a : R) :
    toPowerSeries (monomial n a : BoundedSeries R) = PowerSeries.monomial n a := rfl

theorem coeff_monomial (m n : ℕ) (a : R) :
    coeff m (monomial n a : BoundedSeries R) = if m = n then a else 0 :=
  PowerSeries.coeff_monomial ..

@[simp] theorem norm_monomial (n : ℕ) (a : R) :
    ‖(monomial n a : BoundedSeries R)‖ = ‖a‖ := by simp [monomial]

def X : BoundedSeries R := MvBoundedSeries.X ()

@[simp] theorem toPowerSeries_X :
    toPowerSeries (X : BoundedSeries R) = PowerSeries.X := rfl

theorem coeff_X (n : ℕ) :
    coeff n (X : BoundedSeries R) = if n = 1 then 1 else 0 :=
  PowerSeries.coeff_X n

theorem norm_X_eq : ‖(X : BoundedSeries R)‖ = ‖(1 : R)‖ := MvBoundedSeries.norm_X_eq ()

@[simp] theorem norm_X [NormOneClass R] : ‖(X : BoundedSeries R)‖ = 1 := MvBoundedSeries.norm_X ()

end

/-! ## Coefficient maps -/

section

open Filter
open scoped Topology

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

theorem norm_X_le [NormOneLeOne R] : ‖(X : BoundedSeries R)‖ ≤ 1 := MvBoundedSeries.norm_X_le ()

abbrev C : R →+*₁ BoundedSeries R := MvBoundedSeries.C

abbrev constantCoeff : BoundedSeries R →+*₁ R := MvBoundedSeries.constantCoeff

abbrev map (φ : R →+*₁ S) : BoundedSeries R →+*₁ BoundedSeries S := MvBoundedSeries.map φ

@[simp] theorem toPowerSeries_C (a : R) :
    toPowerSeries (C a : BoundedSeries R) = PowerSeries.C a := rfl

theorem coeff_C (n : ℕ) (a : R) :
    coeff n (C a : BoundedSeries R) = if n = 0 then a else 0 := PowerSeries.coeff_C ..

@[simp] theorem coeff_C_mul (n : ℕ) (a : R) (f : BoundedSeries R) :
    coeff n (C a * f) = a * coeff n f := MvBoundedSeries.coeff_C_mul ..

@[simp] theorem coeff_mul_C (n : ℕ) (a : R) (f : BoundedSeries R) :
    coeff n (f * C a) = coeff n f * a := MvBoundedSeries.coeff_mul_C ..

theorem coeff_zero_eq (f : BoundedSeries R) :
    coeff 0 f = constantCoeff f := by
  rw [coeff_def, Finsupp.single_zero, MvBoundedSeries.coeff_zero_eq]

@[simp] theorem constantCoeff_toPowerSeries (f : BoundedSeries R) :
    PowerSeries.constantCoeff (toPowerSeries f) = constantCoeff f := rfl

@[simp] theorem constantCoeff_X :
    constantCoeff (X : BoundedSeries R) = 0 := MvBoundedSeries.constantCoeff_X ()

theorem norm_C (a : R) : ‖(C a : BoundedSeries R)‖ = ‖a‖ := MvBoundedSeries.norm_C a

theorem map_C (φ : R →+*₁ S) (a : R) : map φ (C a) = C (φ a) :=
  MvBoundedSeries.map_C _ _

theorem constantCoeff_C (a : R) : constantCoeff (C a) = a :=
  MvBoundedSeries.constantCoeff_C _

theorem constantCoeff_map (φ : R →+*₁ S) (f) :
    constantCoeff (map φ f) = φ (constantCoeff f) := rfl

variable (φ : R →+*₁ S)

@[simp] theorem toPowerSeries_map (f : BoundedSeries R) :
    toPowerSeries (map φ f) = PowerSeries.map φ.toRingHom (toPowerSeries f) := rfl

@[simp] theorem coeff_map (f : BoundedSeries R) (n : ℕ) :
    coeff n (map φ f) = φ (coeff n f) := rfl

@[simp] theorem map_monomial (n : ℕ) (a : R) :
    map φ (monomial n a) = monomial n (φ a) :=
  MvBoundedSeries.map_monomial ..

@[simp] theorem map_X : map φ X = X := MvBoundedSeries.map_X φ ()

/-- Bundle a ring map to formal series whose coefficients satisfy the required norm bounds. -/
def mkHom {D : Type*} [SeminormedRing D] (f : D →+* PowerSeries R)
    (hb : ∀ a n, ‖PowerSeries.coeff n (f a)‖ ≤ ‖a‖) :
    D →+*₁ BoundedSeries R :=
  MvBoundedSeries.mkHom f fun a =>
    (Finsupp.uniqueEquiv (M := ℕ) ()).symm.forall_congr_right.mp (hb a)

@[simp] theorem toPowerSeries_mkHom {D : Type*} [SeminormedRing D]
    (f : D →+* PowerSeries R) (hb) (a) :
    toPowerSeries (mkHom f hb a) = f a := rfl

end

end BoundedSeries

end OAI.Analysis.Nonarchimedean
