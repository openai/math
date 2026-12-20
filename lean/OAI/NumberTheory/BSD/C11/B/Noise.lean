module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10

open Filter MeasureTheory
open scoped Topology

abbrev Θ : Type := Set.Icc (-1/4 : ℝ) (1/4)

namespace Noise

/-- Relation: samples differ by translating coordinate `i` by `t`. -/
def Shifted {ι : Type} (i : ι) (t : ℝ) (x y : ι → Θ) : Prop :=
  (y i : ℝ) = (x i : ℝ) + t ∧ ∀ j ≠ i, y j = x j

/-- Diagonal: second derivative of density divided by density. Off diagonal:
product of the scores. -/
def weightTwo {ι : Type} (s b : Θ → ℝ) (i j : ι) (x : ι → Θ) : ℝ := by
  classical
  exact if i = j then b (x i) else s (x i) * s (x j)

end Noise

/-- One compactly supported noise law. -/
structure Noise where
  law : Measure Θ
  prob : IsProbabilityMeasure law
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < 1/4
  support_radius : ∀ᵐ (t : Θ) ∂law, |(t : ℝ)| ≤ radius
  score : Θ → ℝ
  score_measurable : Measurable score
  score_memLp : MemLp score 2 law
  accel : Θ → ℝ
  accel_measurable : Measurable accel
  accel_integrable : Integrable accel law
  raw₁ {ι : Type} [Fintype ι] (i : ι) (f : ℝ → (ι → Θ) → ℝ)
      (hf : Continuous (f 0))
      (h : ∀ᶠ t in 𝓝 0, ∀ x y, Noise.Shifted i t x y → f t x = f 0 y) :
    HasDerivAt
      (fun t => ∫ x, f t x ∂Measure.pi (fun _ => law))
      (∫ x, score (x i) * f 0 x ∂Measure.pi (fun _ => law)) 0
  raw₂ {ι : Type} [Fintype ι] (i j : ι) (f : ℝ → (ι → Θ) → ℝ)
      (hf : Continuous (f 0))
      (h : ∀ᶠ t in 𝓝 0, ∀ x y, Noise.Shifted i t x y → f t x = f 0 y) :
    HasDerivAt
      (fun t => ∫ x, score (x j) * f t x ∂Measure.pi (fun _ => law))
      (∫ x, Noise.weightTwo score accel i j x * f 0 x ∂Measure.pi (fun _ => law)) 0

attribute [instance] Noise.prob

namespace Noise

variable (N : Noise)

abbrev prod (ι : Type) [Fintype ι] : Measure (ι → Θ) :=
  Measure.pi fun _ => N.law

variable {ι : Type} [Fintype ι]

def E (f : (ι → Θ) → ℝ) : ℝ := ∫ x, f x ∂N.prod ι
def D (i : ι) (f : (ι → Θ) → ℝ) : ℝ := N.E fun x => N.score (x i) * f x
def DD (i j : ι) (f : (ι → Θ) → ℝ) : ℝ := N.E fun x => weightTwo N.score N.accel i j x * f x

lemma hasDerivAt_E (i : ι) (f : ℝ → (ι → Θ) → ℝ) (hf : Continuous (f 0))
    (h : ∀ᶠ t in 𝓝 0, ∀ x y, Shifted i t x y → f t x = f 0 y) :
    HasDerivAt (fun t => N.E (f t)) (N.D i (f 0)) 0 := N.raw₁ i f hf h

lemma hasDerivAt_D (i j : ι) (f : ℝ → (ι → Θ) → ℝ) (hf : Continuous (f 0))
    (h : ∀ᶠ t in 𝓝 0, ∀ x y, Shifted i t x y → f t x = f 0 y) :
    HasDerivAt (fun t => N.D j (f t)) (N.DD i j (f 0)) 0 := N.raw₂ i j f hf h

end Noise

class NoiseExistence : Prop where
  exists_noise (r : ℝ) (hr : 0 < r) : ∃ N : Noise, N.radius ≤ r

end OAI.NumberTheory.BSD.C10
