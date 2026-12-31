module

public import OAI.Analysis.AsymptoticField.Integer

/-!
# Envelope tests for the observation

Paper IV, CF.b, variant of "low frequencies" and the "band condition". In
place of testing *all* frequencies in the low band, test envelopes times
the standard harmonics of the rotation frequency. The envelopes have
strictly slower time scale than the rotation, but can track the slot
operations. This avoids Fourier inversion in the shear-clock argument.

Weak errors are defined by test integrals, with a (much less stringent)
pointwise bound as well: this makes exact multiplier rules possible. Band
bounds are given syntactically, by expansions in harmonics to appropriate
precision. Thus we keep weak errors and multiplier bounds separate. No
multiplier bound is required on first variations.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RotatingShear

open Analysis.AsymptoticField Set
open Real (exp)

variable [Scale]

/-- A central time window. `ω`: scanner exponent; `δ`: accuracy exponent. -/
structure Window where
  a : 𝓡
  b : 𝓡
  ω : ℝ
  δ : ℝ
  lt : a < b
  norm_a : ‖a‖ ≤ 1
  length : ‖b - a‖ = 1
  ω_pos : 0 < ω
  δ_pos : 0 < δ

variable (W : Window)

namespace Window

/-- Span of the test. -/
def span := uIcc W.a W.b

/-- Core times: a small margin is left at each end. -/
def core : Set 𝓡 :=
  {t ∈ W.span | exp (-9/10 * W.ω) ≤ ‖t - W.a‖ ∧ exp (-9/10 * W.ω) ≤ ‖W.b - t‖}

/-- Envelope derivative directions. -/
def dirs : Set 𝓡 := {v | ‖v‖ ≤ exp (-4/5 * W.ω)}

/-- Scanner speed. -/
def Ω : 𝓡 := cpowN W.ω

/-- Standard harmonic, with an arbitrary phase so we do not have to
distinguish sine from cosine. -/
def carrier (k : ℤ) (r t : 𝓡) : 𝓡 :=
  ccos (k / 2 * W.Ω * t + r)

/-- Modulate an envelope. -/
def modulate (k : ℤ) (r : 𝓡) (φ : 𝓡 → 𝓡) (t : 𝓡) : 𝓡 :=
  φ t * W.carrier k r t

end Window

/-- Slow envelope with bound `m` on the whole span. -/
structure Slow (φ : 𝓡 → 𝓡) (m : ℝ) : Prop where
  reg : Regular φ
  jet : ∀ t ∈ W.span, JetBound W.dirs φ t m

/-- Test envelope; piece left at each end allows shifting it through
a few shear times. -/
structure Bump (φ : 𝓡 → 𝓡) (m : ℝ) : Prop extends Slow W φ m where
  supp : ∀ t, t ∉ W.core → φ t = 0

/-- Test of unit cost. -/
def Test (ψ : 𝓡 → 𝓡) : Prop :=
  ∃ φ k r, Bump W φ 1 ∧ ψ = W.modulate k r φ

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Pairing against a scalar test. -/
def Window.pair (ψ : 𝓡 → 𝓡) (f : 𝓡 → X) : X :=
  intervalIntegral W.a W.b fun t ↦ ψ t • f t

/-- Weak error at most `m`. The same bound must hold pointwise after
the discount `exp (-W.δ)`. -/
structure Weak (f : 𝓡 → X) (m : ℝ) : Prop where
  ni : NearlyInternalOn f W.span
  bound : ∀ t ∈ W.span, exp (-W.δ) * ‖f t‖ ≤ m
  test : ∀ ⦃ψ⦄, Test W ψ → ‖W.pair ψ f‖ ≤ m

/-- Expansion in harmonics with cost ≤ `m`, up to
an error `exp (-W.δ) * m`. Band functions multiply weak errors. -/
inductive Band : (𝓡 → X) → ℝ → Prop where
  | atom {φ : 𝓡 → 𝓡} (hφ : Slow W φ 1) (k : ℤ) (r : 𝓡) (x : X) :
      Band (fun t ↦ W.modulate k r φ t • x) ‖x‖
  | tiny {f : 𝓡 → X} {m : ℝ} (hf : NearlyInternalOn f W.span)
      (h : ∀ t ∈ W.span, ‖f t‖ ≤ exp (-W.δ) * m) : Band f m
  | mono {f : 𝓡 → X} {m n : ℝ} (hf : Band f m) (h : m ≤ n) : Band f n
  | add {f g : 𝓡 → X} {m n : ℝ} (hf : Band f m) (hg : Band g n) :
      Band (fun t ↦ f t + g t) (max m n)

end StableCascade.RotatingShear

end

end OAI.MathematicalPhysics.NavierStokes
