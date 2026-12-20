module

public import OAI.NumberTheory.HeckeWeil.Prism.Show

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open MeasureTheory T OAI.NumberTheory.Transcendence.Tensor

/-- Radial density in displayed frequency units. -/
def scaled (q : ℕ) (s r : ℝ) : ℝ :=
  if s = 0 then starBeta r else s ^ 4 * beta q (s * r)

/-- Site density. -/
def kernel (q : ℕ) (s : ℝ) (x : Site) : ℝ :=
  scaled q s ‖x‖

/-- Bose measure in frequency units. -/
def flux (q : ℕ) (s : ℝ) : Measure Site :=
  volume.withDensity (fun x => ENNReal.ofReal (kernel q s x))

/-- Aperture density in displayed frequency units. -/
def slice (q : ℕ) (s τ : ℝ) (z : Plane) : ℝ :=
  kernel q s (WithLp.toLp 2 (-τ, z))

/-- Aperture measure in frequency units. -/
def lens (q : ℕ) (s τ : ℝ) : Measure Plane :=
  volume.withDensity (fun z => ENNReal.ofReal (slice q s τ z))

/-- Vertical marginal. -/
def spectrum (q : ℕ) (s τ : ℝ) : Measure ℝ :=
  (lens q s τ).map (· 1)

/-- Standard range for finite-mass oscillator spectra. -/
def scope (q : ℕ) (s τ : ℝ) : Prop :=
  (q = 0 ∧ 0 ≤ s ∧ 0 < τ) ∨ (1 < q ∧ 0 < s ∧ 0 ≤ τ)

end OAI.NumberTheory.HeckeWeil.Prism
