module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Portal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# Forecasts from a regular filling

The control readings in the small-body problem are approximated
by these forecasts on the center-normalized regular solution.
We use the full electric tensors (not projecting to STF);
testing against STF automatically selects only the STF part.

Costs and size parameters for screen solver interfaces are
also collected here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ext Wave Wave.Lab
open scoped Matrix

namespace Optic

variable [Zoom]

/-- Riemann curvature relative to sectional curvature `-Λ`. -/
def curv (Λ : K) (g : KV 4 → KMat 4 4) (x : KV 4) (i j k l : Fin 4) : K :=
  EE.Spot.riemann g x i j k l + Λ * (g x i k * g x j l - g x i l * g x j k)

def hess (Λ : K) (g : KV 4 → KMat 4 4) (x : KV 4) :
    Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → K :=
  EE.Spot.secondFour g (curv Λ g) x

end Optic

variable [Request] [Design] [Block]

/-- Pilot scale exponent. -/
abbrev haze : ℝ := s 400

/-- Regular central response scale exponent. -/
abbrev lumen : ℝ := s 600

/-- Small-body scale exponent. -/
abbrev life : ℝ := s 800

/-- Small-body scale. -/
abbrev ftn : K := mon life

/-- Stereographic radius of the screen. -/
abbrev gate : K := (3 / 2) * ftn

abbrev PierceCost : ℝ := (s 209 : ℝ) * life

abbrev PredMeter : ℝ := c 120

abbrev tidyLoss (k : ℝ) := 10 ^ 40 * k

abbrev tidyReq (k : ℝ) := 10 ^ 50 * k

variable [Loom]

/-- Electric field and its second derivative in an orthonormal frame
(for a center-normalized metric). -/
def optic (g : LabTen) : Signal := fun t =>
  let h := centerMetric g
  let x := ktx t 0
  (Matrix.of fun i j =>
      Optic.curv 1 h x i.succ 0 j.succ 0 / (4 * lapse g ^ 2),
   fun k l => Matrix.of fun i j =>
      Optic.hess 1 h x k.succ l.succ i.succ 0 j.succ 0 / (16 * lapse g ^ 2))

/-- The electric readings at response scale. -/
def lamp (g : LabTen) : Signal := mon (-lumen) • optic g

/-- Forecast of a reading, with time and angle offsets.
For the marked choices of reading, the offsets are determined
by the calibration equations `Marks.pred`. -/
def fore (g : LabTen) (δ : KV 2) (χ : Signal) : K :=
  let Q := getQ (centerConn g) * turntable (-δ 1)
  ∫ᶻ t in 0..K.pi, Spectrum.dot (Spectrum.observe Q (lamp g t)) (χ (t + δ 0))

def Marks.pred (M : Marks) (g : LabTen) (x : KV 2) : KV 2 :=
  M.inv *ᵥ ((fun i => fore g (M.step x) (M.ticks i)) - M.target)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
