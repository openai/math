module

public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.Integer


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace FourierTransform
open Filter Set

variable [Scale]

/-- Size of support (valuation radius). -/
def Short {Y : Type*} [Zero Y] (f : 𝓡 → Y) (R : ℝ) : Prop :=
  ∀ ⦃x : 𝓡⦄, R < ‖x‖ → f x = 0

section

variable {Y : Type} {Y₀ : ℕ → Type}
variable [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Integral on the whole line for functions of bounded support. -/
def whole (f : 𝓡 → Y) : Y := Classical.epsilon fun y =>
  ∀ᶠ r : 𝓡 in atTop, intervalIntegral (-r) r f = y

/-- Integrable in our restricted sense: nearly internal with bounded support. -/
structure Whole (f : 𝓡 → Y) : Prop where
  ni : NearlyInternal f
  exists_short : ∃ R, Short f R

end

/-- Unnormalized Colombeau Fourier transform. -/
def cft (f : 𝓡 → 𝓒) (ξ : 𝓡) : 𝓒 :=
  whole fun x => wave (-ξ * x) * f x

/-- Inverse Colombeau Fourier transform. -/
def icft (f : 𝓡 → 𝓒) (x : 𝓡) : 𝓒 :=
  cft f (-x) / (2 * cpi : 𝓡)

/-- Uniform derivative rate at most `d`, certifying localization in frequency.
`d` should be nonnegative. -/
def Band (f : 𝓡 → 𝓒) (d : ℝ) : Prop :=
  ∃ A : ℝ, ∀ x, JetBound {v : 𝓡 | ‖v‖ * d ≤ 1} f x A

/-- Test functions: smooth, of bounded support, band-limited. -/
structure Test (f : 𝓡 → 𝓒) : Prop where
  reg : Regular f
  exists_short : ∃ R, Short f R
  exists_band : ∃ d, Band f d

/-- Convolution. -/
def cconv (f g : 𝓡 → 𝓒) (x : 𝓡) : 𝓒 :=
  whole fun y => f y * g (x - y)

/-- Fourier multiplier associated to a test symbol. Unlike the composition of
two transforms this also works for inputs not of bounded support. -/
def cmul (m f : 𝓡 → 𝓒) : 𝓡 → 𝓒 :=
  cconv (icft m) f

variable {X : Type} {X₀ : ℕ → Type}
variable [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- A regular family of test functions, with uniform position and frequency bounds.
No control of sizes or parameter derivatives is implicit; for quantitative bounds
combine with `JetBound`. -/
structure TestOn (m : X → 𝓡 → 𝓒) (S : Set X) : Prop where
  reg : RegularOn (Function.uncurry m) (S ×ˢ univ)
  exists_short : ∃ R, ∀ x ∈ S, Short (m x) R
  exists_band : ∃ d, ∀ x ∈ S, Band (m x) d

end FourierTransform

end

end OAI.Analysis.AsymptoticField
