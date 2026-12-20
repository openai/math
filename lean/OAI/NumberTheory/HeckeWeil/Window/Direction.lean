module

public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.HeckeWeil.Prism.PL.Basic
public import OAI.NumberTheory.HeckeWeil.Band
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Plane aperture metric, polygons and strip fees

Analytic conventions for transverse-packet interface. Plane coordinate with index 1
(the second coordinate) is vertical. Frequencies on the positive half-line correspond to log slopes
via negative log.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Win.Phys

open OAI.NumberTheory.Transcendence.Tensor ProbabilityTheory Set Filter

/-- A function on the frequency plane. -/
abbrev Orb := Plane → ℝ

/-- Vertical segment. -/
def seg (z : Plane) : ℝ := max (z 1) 0

/-- Through-origin PL function. -/
structure HP (B : Orb) : Prop where
  pl : Prism.IsPL B
  hom {t : ℝ} (ht : 0 ≤ t) (z : Plane) : B (t • z) = t * B z

/-- Coercive polygon direction containing the vertical segment as summand.
Require the remainder support non-negative too to allow the vertical packet.
-/
structure Direction (D : Orb) : Prop extends HP D where
  convex : ConvexOn ℝ univ D
  thick : ∃ c : ℝ, 0 < c ∧ ∀ z, c * ‖z‖ ≤ D z
  le : seg ≤ D
  remainder : ConvexOn ℝ univ (D - seg)

/-- Perturbation for the transverse ray. -/
structure Body (D B : Orb) : Prop extends HP B where
  convex : ∀ᶠ t : ℝ in atTop, ConvexOn ℝ univ (t • D + B)

/-- Strip radii for a band, closed endpoints. -/
def strip (I : Band) := Icc (Real.exp (-I.hi)) (Real.exp (-I.lo))

/-- Packet fee excess. -/
structure Fee (I : Band) (f : Orb) : Prop where
  pl : Prism.IsPL f
  nonneg : ∀ z, 0 ≤ f z
  supported : ∀ z, z 1 ∉ strip I → f z = 0

/-- Read off at vertical frequency. -/
def vertical (f : ℝ → ℝ) (z : Plane) := f (z 1)

/-- A fee depending only on vertical frequency. -/
structure OneFee (I : Band) (f : ℝ → ℝ) : Prop where
  pl : Prism.IsPL f
  nonneg : ∀ r, 0 ≤ f r
  supported : ∀ r ∉ strip I, f r = 0

/-- Gaussian body weight. -/
def weight (B : Orb) : ℝ :=
  ∫ z, B z ^ 2 ∂stdGaussian Plane

/-- Aperture metric square (on differences). -/
def metric (n : ℝ) (B f : Orb) : ℝ :=
  n * weight B +
    ∫ z, ((B z + f z) ^ 2 - B z ^ 2) / (Real.pi * ‖z‖ ^ 4)

end OAI.NumberTheory.HeckeWeil.Win.Phys
