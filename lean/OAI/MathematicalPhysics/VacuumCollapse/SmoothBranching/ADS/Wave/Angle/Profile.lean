module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Slots

/-!
# Plateau profiles

Radiation prototypes used for angular synthesis in the reflecting argument
(ADS `isynth`). Defined for densities in a **body frame** where the plateau
normal is vertical. Thus we examine a thin band near the standard equator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

/-- Power of Λ = log(1/d). -/
def logPower (a : ℝ) : K := K.exp (K.real a * K.logSize.log)

/-- Latitude weight. -/
def weight (y : K) : K := (1 + |y|) ^ 8

/-- Profile at a scale. Use the third coordinate ℓ y of the sphere point,
not the latitude angle. Then the area factor for the convention of
probability measure and longitude probability is ℓ/2. Outside the range of
that coordinate `KS2.longitude` gives a pole; our densities are supported
away from the poles. -/
def band (ρ : KS2 → K) (ℓ y φ : K) : K :=
  ℓ / 2 * ρ (KS2.longitude φ (ℓ * y))

/-- Longitude marginal. -/
def marginal (ρ : KS2 → K) (ℓ φ : K) : K :=
  ∫ᶻ y, band ρ ℓ y φ

def scaledLap (ℓ : K) (ρ : KS2 → K) : KS2 → K :=
  (ℓ ^ 2) • KS2.lap ρ

structure Lip (T : K) (b : K → K) : Prop where
  value (φ : K) : |b φ| ≤ T
  diff (φ h : K) : |b (φ+h) - b φ| ≤ T * |h|

/-- Second differences on the longitude circle; a convenient bound for
dealing with cusps. -/
structure Zyg (T : K) (b : K → K) : Prop where
  value (φ : K) : |b φ| ≤ T
  diff (h : K) : 0 < h → h ≤ 1 →
    (∫ᶻ φ in 0..(2*K.pi), (b (φ+h) - 2 * b φ + b (φ-h)) ^ 2) ≤ T^2 * h^3

/-- Errors gaining a power even in longitude Lipschitz norm. -/
structure Lint (ℓ : K) (ρ : KS2 → K) : Prop where
  lifts : Lifts ρ
  support (x : KS2) : ρ x ≠ 0 → |x.1 2| ≤ 1/2
  lip : ∃ T, High 0 T ∧ ∀ y, Lip (T / weight y) (band ρ ℓ y)

/-- Zonal model for a family of profiles. -/
structure Ground (ℓ : K) (B : KS2 → K) : Prop where
  lifts : Lifts B
  support (x : KS2) : B x ≠ 0 → |x.1 2| ≤ 1/2
  zonal (y φ : K) : band B ℓ y φ = band B ℓ y 0
  symm (y : K) : band B ℓ (-y) 0 = band B ℓ y 0
  mass : marginal B ℓ 0 = 1
  soft (y : K) (ε : ℝ) : 0 < ε → |band B ℓ y 0| ≤ logPower ε / weight y

/-- In a satellite response, a variation of broad radiation. -/
structure Wide (ℓ : K) (ρ : KS2 → K) : Prop where
  smooth : SmoothZ ρ Set.univ
  support (x : KS2) : ρ x ≠ 0 → |x.1 2| ≤ 1/2
  lip : ∃ T, Price 0 T ∧ ∀ y,
    Lip (T / weight y) (band ρ ℓ y) ∧ Lip (T / weight y) (band (scaledLap ℓ ρ) ℓ y)

variable [Request] [Design]

/-- Profile residual with good second difference control. In
ordinary (non-satellite) channels, its longitude marginal must meet a
particularly stringent estimate to keep the sum of errors over dyads
under control. The slot in that estimate allows demanding any
small absolute coefficient in front of 1/Λ. -/
structure Veil (sat : Bool) (ℓ vert : K) (ρ : KS2 → K) : Prop where
  smooth : SmoothZ ρ Set.univ
  support (x : KS2) : ρ x ≠ 0 → |x.1 2| ≤ 1/2
  zyg (k : ℕ) (y : K) :
    Zyg (logPower (-1/5) / weight y) (band ((scaledLap ℓ)^[k] ρ) ℓ y)
  zonal : vert ≠ 0 → ∀ (k : ℕ) (y φ : K),
    band ((scaledLap ℓ)^[k] ρ) ℓ y φ = band ((scaledLap ℓ)^[k] ρ) ℓ y 0
  ordinary : sat = false →
    Zyg (1 / (c 10.9 * K.logSize)) (marginal ρ ℓ)

/-- Admissible profile relative to the ground model B. In satellite
channels this describes the direct (narrow) component, and a wide
profile can be superposed. -/
def Clean (sat : Bool) (ℓ vert : K) (B ρ : KS2 → K) : Prop :=
  ∃ C D, Veil sat ℓ vert C ∧ Lint ℓ D ∧ ρ = B + C + D

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle
