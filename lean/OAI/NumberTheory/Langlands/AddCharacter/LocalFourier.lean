module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero
public import OAI.NumberTheory.Langlands.AddCharacter
public import OAI.NumberTheory.Langlands.LocalSB
public import OAI.NumberTheory.Langlands.LocalFieldBasic
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Local Fourier transform and self-dual measure

The Fourier transform here has plus sign in `ψ`. For nontrivial `ψ` we use
the measure characterized by inversion on Schwartz–Bruhat functions.
-/

public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.AddCharacter

open MeasureTheory.Langlands

@[expose] section Explicit

variable {R : Type*} [CommRing R] [TopologicalSpace R] [MeasurableSpace R]

/-- Scalar Fourier integral with explicit measure. -/
def fourierWith (ψ : AddCharacter R) (μ : Measure R) (f : R → ℂ) (y : R) : ℂ :=
  ∫ x, (ψ (x * y) : ℂ) * f x ∂μ

/-- Vector Fourier integral with explicit measure. -/
def fourierVecWith {ι : Type*} [Fintype ι] (ψ : AddCharacter R)
    (μ : Measure (ι → R)) (f : (ι → R) → ℂ) (y : ι → R) : ℂ :=
  ∫ x, (ψ (x ⬝ᵥ y) : ℂ) * f x ∂μ

end Explicit

variable {K : Type} [NontriviallyNormedField K] [MeasurableSpace K]

/-- Self-duality characterized by Fourier inversion. -/
@[expose] def SelfDual (ψ : AddCharacter K) (μ : Measure K) : Prop :=
  IsAddHaarMeasureForMapOrZero μ ∧ ∀ f : K → ℂ, IsLocalSB f → ∀ x,
    ψ.fourierWith μ (ψ.fourierWith μ f) x = f (-x)

theorem SelfDual.isAddHaarMeasure {ψ : AddCharacter K} {μ : Measure K}
    (h : ψ.SelfDual μ) : μ.IsAddHaarMeasure :=
  h.1.haar

theorem selfDual_iff_of_borel [BorelSpace K] {ψ : AddCharacter K} {μ : Measure K} :
    ψ.SelfDual μ ↔ μ.IsAddHaarMeasure ∧ ∀ f : K → ℂ, IsLocalSB f → ∀ x,
      ψ.fourierWith μ (ψ.fourierWith μ f) x = f (-x) :=
  and_congr isAddHaarMeasureForMapOrZero_iff_of_ae Iff.rfl

variable [LocalFld K] [BorelSpace K]

open Classical in
/-- Self-dual Haar measure for a nontrivial character. -/
def haar (ψ : AddCharacter K) : Measure K :=
  if h : ∃ μ, ψ.SelfDual μ then h.choose else Measure.addHaar

instance (ψ : AddCharacter K) : ψ.haar.IsAddHaarMeasure := by
  unfold haar
  split
  · rename_i h
    exact h.choose_spec.isAddHaarMeasure
  · infer_instance

theorem selfDual_haar_of_exists (ψ : AddCharacter K) (h : ∃ μ, ψ.SelfDual μ) :
    ψ.SelfDual ψ.haar := by
  rw [haar, dite_eq_left h]
  exact h.choose_spec

/-- Local Fourier transform. -/
@[expose] def fourier (ψ : AddCharacter K) : (K → ℂ) → K → ℂ :=
  ψ.fourierWith ψ.haar

/-- Local Fourier transform in finitely many variables. -/
@[expose] def fourierVec {ι : Type*} [Fintype ι] (ψ : AddCharacter K) :
    ((ι → K) → ℂ) → (ι → K) → ℂ :=
  ψ.fourierVecWith (Measure.pi fun _ => ψ.haar)

end OAI.NumberTheory.Langlands.AddCharacter
end
