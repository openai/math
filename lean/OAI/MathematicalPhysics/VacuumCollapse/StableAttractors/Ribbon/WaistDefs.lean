module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.TubeSpan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase

/-!
# Annular radiation and shutter

The transverse waist field and the longitudinal shutter (the window in the optical
label `u`). The waist field is a smooth real "amplitude" concentrated on
`2 ≤ |x|/ℓ ≤ 4` (Euclidean length). Its intensity (amplitude squared) has an explicit
Poisson potential giving prescribed transverse potential jets at the centre.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public section
noncomputable section

/-! ## The shutter

Here `χ r u` is the manuscript's χ(u/r), but with smaller support.
-/
namespace Shutter

def bump (z : ℝ) : ℝ := expNegInvGlue (1 - (2*z)^2)
def mass : ℝ := ∫ z in (-2:ℝ)..2, bump z ^ 2
def χ (r u : ℝ) : ℝ := bump (u/r) / Real.sqrt mass
def W (r u : ℝ) : ℝ := χ r u ^ 2 / r
def V (r u : ℝ) : ℝ := ∫ t in -2*r..u, W r t

/-- Taper with a floor, normalized to be ≤1 when `|ℓ| ≤ 1`. -/
def T (r ℓ u : ℝ) : ℝ := (χ r u + ℓ^30)/(1 + χ 1 0)

end Shutter

/-- Annular inputs. In proofs N is standard. -/
structure Ann (N : ℕ) where
  /-- Prescribed transverse gradient (leading kick). -/
  w : X 2
  /-- Higher jets of the gradient, in the first direction. -/
  c : ℝ → Fin N → X 2
  /-- Constant rotation/reflection defining the screen axes. -/
  O : Mat 2

/-- Rotated tube coordinates → original tube coordinates. -/
def turn (O : Mat 2) (x : X 4) : X 4 := ixt (x 0) (O.mv (xx x)) (x 3)

/-! ## Transverse shape: radial background plus prescribed harmonic modes -/

namespace Profile

variable {N : ℕ}
abbrev Coeffs (N : ℕ) := Fin (N+1) → X 2

def r2 (y : X 2) := y 0 ^ 2 + y 1 ^ 2
def shell (t : ℝ) := Real.smoothTransition (t-4) * Real.smoothTransition (16-t)
def cut (y : X 2) := Real.smoothTransition (9-r2 y)

def mon (n : ℕ) (y : X 2) := (y 0 + y 1 * Complex.I)^n / (Nat.factorial n : ℂ)

def mode (j : ℕ) (k : Fin 2) (y : X 2) : ℝ :=
  cut y * (if k = 0 then (mon (j+1) y).re else (mon (j+1) y).im)

def q (j : ℕ) (k : Fin 2) (y : X 2) : ℝ :=
  ∑ i : Fin 2, pd i (pd i (mode j k)) y

/-- Big enough to absorb either sign of all the nonradial terms in the intensity. -/
def A (v : Coeffs N) : ℝ :=
  1 + ∑ j : Fin (N+1), ∑ k, (v j k ^ 2 + ⨆ y, q j k y ^ 2)

/-- Smooth square root of the intensity. The shell equals 1 on the support of `q`. -/
def shape (v : Coeffs N) (y : X 2) : ℝ :=
  shell (r2 y) * Real.sqrt (A v - ∑ j : Fin (N+1), ∑ k, v j k * q j k y)

end Profile

namespace Ann
variable {N : ℕ} (a : Ann N)
def profile (u : ℝ) (y : X 2) : ℝ :=
  Profile.shape (N := N) (Fin.cons a.w (a.c u)) y

/-- Normalized waist profile in unrotated tube coordinates. -/
def normProfile (s : Span) (u : ℝ) (y : X 2) : ℝ :=
  Shutter.χ s.r u * a.profile u (a.O.tp.mv y)

/-- Real TT datum (circular polarization). -/
def waist (s : Span) (u : ℝ) (x : X 2) : ℝ :=
  s.lam / Real.sqrt s.ℓ / Real.sqrt s.r * a.normProfile s u (s.ℓ⁻¹ • x)

end Ann
end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
