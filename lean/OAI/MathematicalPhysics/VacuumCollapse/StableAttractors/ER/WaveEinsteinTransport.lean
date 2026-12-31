module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel

/-!
# Transport quantities for V E1, EHigh

The ray equations in the metric/frequency variables. Spin frames.
Instantaneous scalar rate for displacement transport.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open Raw

/-- Metric and frequency along a null ray, to first order.
At the given parameter value t, g and ξ follow the Hamilton drift
for velocity u ξ times scalar speed σ. We also allow the frequency
to have additional radial rate ν (frequency normalization). -/
structure HamAt (I : Set ℝ) (t : ℝ) (g : ℝ → Ten ℝ) (ξ : ℝ → X 4)
    (p : Four (Ten ℝ)) (σ : ℝ) (ν : ℝ := 0) : Prop where
  det : Mat.det (unpack (g t)) ≠ 0
  ne : ξ t ≠ 0
  null : quad (invTen (g t)) (ξ t) = 0
  metric : HasDerivWithinAt g (σ • gDrift (invTen (g t)) p (ξ t)) I t
  freq : HasDerivWithinAt ξ (σ • freqDrift (invTen (g t)) p (ξ t) + ν • ξ t) I t

def rotScreen (e : Basis2 ℝ) (θ : ℝ) : Basis2 ℝ :=
  ![Real.cos θ • e 0 + Real.sin θ • e 1, -(Real.sin θ) • e 0 + Real.cos θ • e 1]

def screenDet (g : Ten ℝ) (e f : Basis2 ℝ) : ℝ :=
  bil g (e 0) (f 0) * bil g (e 1) (f 1) - bil g (e 1) (f 0) * bil g (e 0) (f 1)

/-- Local angle from axes e to axes f. -/
def screenAngle (g : Ten ℝ) (e f : Basis2 ℝ) : ℝ :=
  2 * Real.arctan (bil g (e 1) (f 0) / (1 + bil g (e 0) (f 0)))

/-- Ray flux factor in rescaled variables (see also Fourth.Rays.Flag). -/
def fluxFactor (g : Ten ℝ) (ξ : X 4) : ℝ :=
  density g * |mv (invTen g) ξ 0|

/-- Scalar rate in slice time: scale term minus half the log flux
derivative. -/
def Frozen.gainRate (s : Frozen) (g : TenF) (x ξ : X 4) : ℝ :=
  let u := invTen (g x)
  let v := (mv u ξ 0)⁻¹ • (mv u ξ, freqDrift u (grad4 g x) ξ)
  (-(z (s.a x) ⬝ᵥ v.1)) -
    fderiv ℝ (fun p => Real.log (fluxFactor (g p.1) p.2)) (x, ξ) v / 2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
