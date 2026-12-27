module
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicNorm


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

abbrev Qbar := AlgebraicClosure ℚ

/-- A level (totally imaginary Galois number field). -/
structure Level where
  K : IntermediateField ℚ Qbar
  [finite : NumberField K]
  [normal : IsGalois ℚ K]
  imaginary : IsEmpty (K →+* ℝ)

attribute [instance] Level.finite Level.normal

instance : CoeSort Level Type := ⟨fun F => F.K⟩

def degree (K : Type) [Field K] [CharZero K] := Module.finrank ℚ K

/-- Normalization at all places: extending the usual absolute values on ℚ. -/
def Arch (v : ℚ → ℝ) : Prop := ∀ a, v a = |(a : ℝ)|

def Padic (p : ℕ) (v : ℚ → ℝ) : Prop :=
  p.Prime ∧ ∀ a, v a = (padicNorm p a : ℝ)

abbrev Place (K : Type) [Field K] :=
  {v : AbsoluteValue K ℝ //
    Arch (fun a => v (a : K)) ∨ ∃ p, Padic p (fun a => v (a : K))}

variable {K : Type} [Field K]

def base (v : Place K) (a : ℚ) := v.val (a : K)

/-- Galois normalization: local degree / global degree,
i.e. reciprocal of the number above the rational place. -/
def placeMass (F : Level) (v : Place F) : ℝ :=
  1 / Nat.card {w : Place F // base w = base v}

def restrict [CharZero K] [IsGalois ℚ K] (j : K →ₐ[ℚ] Qbar) (σ : Gal(Qbar/ℚ)) :
    Gal(K/ℚ) :=
  letI := j.toRingHom.toAlgebra
  σ.restrictNormal K

def Level.res (F : Level) := restrict F.K.val

abbrev Time := ℝ × Gal(Qbar/ℚ)

abbrev Label := Place Qbar ⊕ Time


/-! ## Poles -/

structure Band where
  F : Level
  g : Gal(F/ℚ)
  a : ℝ
  b : ℝ
  lt : a < b

def Band.set (c : Band) : Set Time :=
  {z | z.1 ∈ Set.Ico c.a c.b ∧ c.F.res z.2 = c.g}

inductive Cell where
  | place (F : Level) (v : Place F)
  | time (c : Band)

def Cell.set : Cell → Set Label
  | .place F v => Sum.inl '' {w | ∀ x : F, w.val x = v.val x}
  | .time c => Sum.inr '' c.set

def Cell.mass : Cell → ℝ
  | .place F v => placeMass F v
  | .time c => (c.b - c.a) / degree c.F

def infinity : Set Label := Sum.inl '' {w | Arch (base w)}

def poleSpace : Submodule ℝ (Label → ℝ) :=
  .span ℝ (insert (infinity.indicator 1)
    (Set.range fun c : Cell => c.set.indicator 1))

/-- Finite sums of (weighted) cell indicators. We included the archimedean
indicator explicitly, itself a finite disjoint union of cells. -/
abbrev Pole := ↥poleSpace

def Cell.pole (c : Cell) : Pole :=
  ⟨c.set.indicator 1, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self c))⟩

def H : Pole := ⟨infinity.indicator 1, Submodule.subset_span (Set.mem_insert _ _)⟩

def Pin (A : Pole) : Prop := ∀ z, A.val (.inr z) = 0

/-! ## Seams -/

open scoped ContDiff

def Regular {G : Type} (p : G → ℝ → ℝ) : Prop :=
  let f := fun σ (t : ℝ) => Real.exp (t/2) * p σ t
  (∀ σ, ContDiff ℝ ∞ (f σ)) ∧
  ∃ a : ℝ, 1/2 < a ∧ ∀ n : ℕ, ∃ C : ℝ, ∀ σ t,
    |iteratedDeriv n (f σ) t| ≤ C * Real.exp (-a * |t|)

def Admissible (s : Time → ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
    (j : K →ₐ[ℚ] Qbar) (p : Gal(K/ℚ) → ℝ → ℝ),
    Regular p ∧ ∀ t σ, s (t,σ) = p (restrict j σ) t

def seamSpace : Submodule ℝ (Time → ℝ) := .span ℝ {s | Admissible s}

/-- All admissible seam thicknesses (we use span for the module structure). -/
abbrev Seam := ↥seamSpace

def Seam.Compact (s : Seam) : Prop :=
  ∃ M : ℝ, ∀ t σ, s.val (t,σ) ≠ 0 → |t| ≤ M

variable [NumberField K] [IsGalois ℚ K]

def Presents (j : K →ₐ[ℚ] Qbar) (p : Gal(K/ℚ) → ℝ → ℝ) (s : Seam) : Prop :=
  ∀ t σ, s.val (t,σ) = p (restrict j σ) t

/-- Given any regular thickness on a finite Galois field, use this seam. -/
def lift (j : K →ₐ[ℚ] Qbar) (p : Gal(K/ℚ) → ℝ → ℝ) (h : Regular p) : Seam :=
  ⟨fun z => p (restrict j z.2) z.1, Submodule.subset_span
    ⟨K, inferInstance, inferInstance, inferInstance, j, p, h, fun _ _ => rfl⟩⟩

/-! ## Weights -/

open MeasureTheory

/-- The constants for Riemann–Roch. The energy formula
is specified separately in the spectral part. -/
structure Weights where
  width : Pole →ₗ[ℝ] ℝ
  cell (c : Cell) : width c.pole = c.mass
  width_H : width H = 1
  μ : Seam →ₗ[ℝ] ℝ
  ν : Seam →ₗ[ℝ] ℝ
  energy : Seam → ℝ
  nonneg (s) : 0 ≤ energy s
  presents (s : Seam) :
    ∃ (F : Level) (p : Gal(F/ℚ) → ℝ → ℝ), Regular p ∧ Presents F.K.val p s
  integrals {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      (j : K →ₐ[ℚ] Qbar) (p : Gal(K/ℚ) → ℝ → ℝ) (s : Seam)
      (h : Presents j p s) :
    μ s = (∑' g, ∫ t, p g t) / degree K ∧
    ν s = (∑' g, ∫ t, Real.exp t * p g t) / degree K ∧
    ∀ g, Integrable (p g) ∧ Integrable (fun t => Real.exp t * p g t)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
