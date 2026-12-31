module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic

/-!
# Flat wave conventions

Time-harmonic equation at a focus ([V], K3.3). We use phases
`k(T-d·X)`, so incoming radiates as `exp(+ikR)`, outgoing as
`exp(-ikR)`. Here R=|X|. Functions additionally depending on a
slow parameter (axis time) are on `X 4`, coordinate zero slow.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

set_option autoImplicit false

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Real

def cis (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

/-- Plane synthesis. -/
def plane (k : ℝ) (B : X 3 → ℂ) (x : X 3) : ℂ :=
  ∫ d, cis (-k * dotProduct d x) * B d ∂(area 3)

/-- Helmholtz operator Δ+k². -/
def hel (k : ℝ) (u : X 3 → ℂ) (x : X 3) : ℂ :=
  (∑ i : Fin 3, pd i (pd i u) x) + (k^2 : ℝ) • u x

/-- Outgoing Helmholtz inverse on rapid forcing. -/
def helm (k : ℝ) (f : X 3 → ℂ) (x : X 3) : ℂ :=
  (-(4 * π)⁻¹ : ℝ) • ∫ y, (len (x - y))⁻¹ • (cis (-k * len (x - y)) * f y)

/-- Helmholtz operator in space only, leaving slow time passive. -/
def hel4 (k : ℝ) (u : X 4 → ℂ) (x : X 4) : ℂ :=
  hel k (fun y => u (X.cons (x 0) y)) (X.tail x)

/-- Outgoing inverse with passive slow time. -/
def helm4 (k : ℝ) (f : X 4 → ℂ) (x : X 4) : ℂ :=
  helm k (fun y => f (X.cons (x 0) y)) (X.tail x)

/-- Incoming and outgoing leading amplitudes (labeled by direction of propagation). -/
def Radiates (k : ℝ) (u a b : X 3 → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ R : ℝ, ∀ r : ℝ, R ≤ r → ∀ d ∈ shell 3,
    ‖r • u (r • d) - (cis (k * r) * a (-d) + cis (-k * r) * b d)‖ ≤ ε

/-! ## Fourier support

Elementary formulation via exact reproduction by compact frequency
cutoffs. For intuition, this corresponds to support of a distributional
Fourier transform in the indicated closed ball.
-/

namespace BandImpl

open Torus Gauge
open scoped ContDiff

abbrev V := X 3

/-- Continuous field of polynomial growth (`br` is Japanese bracket). -/
structure Poly (f : V → ℂ) : Prop where
  cont : Continuous f
  growth : ∃ n : ℕ, ∀ x : ℋ V, ordinary.Dom (f x) (br x ^ n)

/-- A smooth compactly supported multiplier. -/
structure Mult where
  val : V → ℂ
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val

instance : CoeFun Mult (fun _ => V → ℂ) := ⟨Mult.val⟩

/-- Kernel by inverse Fourier transform. -/
def Mult.ker (m : Mult) := ift m

/-- Action on fields via convolution. -/
def Mult.op (m : Mult) (f : V → ℂ) : V → ℂ := fun x => ∫ y, m.ker y * f (x - y)

/-- The multiplier equals 1 in a strictly larger ball. -/
def Adapted (c : V) (r : ℝ) (m : Mult) : Prop :=
  ∃ s, r < s ∧ ∀ w, len (w - c) ≤ s → m w = 1

/-- Polynomial-growth field with Fourier support in a closed ball. -/
structure FS (c : V) (r : ℝ) (f : V → ℂ) : Prop where
  poly : Poly f
  reproduce (m : Mult) : Adapted c r m → m.op f = f

def slice (u : X 4 → ℂ) (t : ℝ) : V → ℂ := fun y => u (X.cons t y)

end BandImpl

open BandImpl in
/-- Spatial bandlimitation with a passive time parameter. On each time slice,
the field and all its (spacetime) derivatives are of polynomial growth and
have Fourier support in the given frequency ball. -/
structure Band (S : Set ℝ) (c : X 3) (r : ℝ) (u : X 4 → ℂ) : Prop where
  regular : COn ⊤ u {x | x 0 ∈ S}
  fs (w : List (Fin 4)) {t : ℝ} (ht : t ∈ S) : FS c r (slice (pds w u) t)

/-- Spatial bandlimitation around `-k d` at width `|k|*b`, with arbitrarily
small *standard* slack for hyper-fields. -/
def HyperBand (S : Set ℝ) (d : X 3) (b k : ℝ) (u : ℋ (X 4 → ℂ)) : Prop :=
  ∀ ε : ℝ, |k| * b < ε → Ev (Band S (-k • d) ε u)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic
