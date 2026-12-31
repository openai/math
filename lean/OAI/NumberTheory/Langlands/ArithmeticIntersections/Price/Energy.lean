module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraDefs
public import OAI.NumberTheory.Langlands.FrobLaw
public import OAI.NumberTheory.Langlands.Profile.Basic
public import Mathlib.Data.EReal.Operations

/-!
# Artin energy and active prices

Definitions only. Spectrum claims (validity, identification by Artin comparison)
are separate. Unnormalized spectral energy convention:
`modeMeasure` is the measure in Fourier inversion (hence divided by 2π when
inserted); the multiplication by dimension is explicit. Height uses half
the squared sample-norm when that norm includes the dimension and 1/(2π).
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Artin energy on a real signal. -/
def energy (f : TimeGroup Gal(K/ℚ) → ℝ) : ℝ≥0∞ :=
  spectralEnergy (modeMeasure (ramPrimes K) (frobLaw K)) (fun z => f z)

/-- Price, per unit of rank multiplier. For `f.mass < w`. -/
def price (w : ℝ) (f : Profile Gal(K/ℚ)) : EReal :=
  (((w - f.mass) * f.moment : ℝ) : EReal) + energy K f.signal

/-- Affine intercept for finite-energy profiles. -/
def intercept (f : Profile Gal(K/ℚ)) : ℝ :=
  (energy K f.signal).toReal - f.mass * f.moment

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
