module

public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.Expo.ExponentPriorities
public import OAI.Analysis.AsymptoticField.Integer


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier

open Analysis.AsymptoticField Set
open Real (exp)

variable [Scale] [p : Params]

/-- Sharp-norm landmark. -/
abbrev cap (i : ℚ) := exp (p.B i)

/-- Power of the shear scale. -/
abbrev sp (a : ℝ) := cpowN (Expo.shear * a)

/-- Shear rate. -/
def S : 𝓡 := cpowN Expo.shear

def B : 𝓡 := cpowN (Expo.κ * 0.82)

/-- Tilt slope for the lens. -/
def α : 𝓡 := cpowN (Expo.κ * (-1.23))

/-- Final-angle horizontal carrier ratio, probe to shear (sign suppressed). -/
def theta : 𝓡 := cfloor (cpowN (p.B 797)) + sp (-5)

def P₀ : 𝓡 := cpowN (p.B 730)

/-- Horizontal probe frequency, length-normalized, in cycles. -/
def probe : 𝓡 := P₀ / B ^ 2

/-- Tilt slope for final shear. -/
def α₂ : 𝓡 := probe / theta

/-- Horizontal probe frequency, length-normalized, in radians. -/
def mu : 𝓡 := 2 * cpi * probe

/-- Focus coordinate. -/
def u (f t : 𝓡) : 𝓡 := S * (t - f)

/-- Grazing parameter (width in wavenumber). -/
def Δ : 𝓡 := cpowN (-(Expo.shear / 100))

/-- First jump; a₁+a₂=2, √a₁ √a₂=Δ e. -/
def a₁ : 𝓡 := 1 + csqrt (1 - (Δ * cexp 1) ^ 2)

/-- Second jump magnitude; ≪a₁. -/
def a₂ : 𝓡 := 2 - a₁

/-- Target amplification. -/
def gain : 𝓡 := cpowN Expo.gain

/-- Log amplification. -/
def Λ : 𝓡 := clog gain

namespace Grazing

def speed : 𝓡 := S / csqrt Δ

/-- Normalized resonance coordinate u/√Δ. -/
def v (f t : 𝓡) := speed * (t - f)

/-- Margin at turning points. -/
def lip : 𝓡 := (csqrt Λ)⁻¹

/-- Limiting log-gain density √(1−v⁴). -/
def density (x : 𝓡) := csqrt (1 - x ^ 4)

end Grazing
open Grazing

/-- Use the resonance only as far as this value of |v|. -/
def cut : 𝓡 := 1 - lip

def area : 𝓡 := intervalIntegral (-cut) cut density

/-- Twice-coupling in the resonance model. -/
def Grazing.power := 2 * Λ / area * speed

/-- Peak vorticity parameter (divide by axial length at focus). -/
def burst : 𝓡 := power / Δ

def cutL (f : 𝓡) := f + -(cut / speed)
def cutR (f : 𝓡) := f + cut / speed

/-- Fraction of resonance area swept out (clipped). -/
def progress (f t : 𝓡) :=
  intervalIntegral (-cut) (min cut (max (-cut) (v f t))) density / area

/-- Growth weight for the fundamental. -/
def rise (f t : 𝓡) : 𝓡 := cexp (Λ * progress f t)

/-- Approximate crossing location (m ≥ 2). -/
def loc (m : 𝓡) := csqrt (m - 1)

/-- Width of the time-weight ramp (in u units). -/
def rampWidth (m : 𝓡) := 1.002 * Δ * m / loc m

def ramp (m a x : 𝓡) :=
  min (rampWidth m) (max 0 (a + rampWidth m / 2 - x))

/-- Time-dependent part of the probe weight (m ≥ 2). -/
def bump (m f t : 𝓡) : 𝓡 :=
  0.600 / csqrt Δ * (ramp m (loc m) (u f t) + ramp m (-loc m) (u f t))

end PressureFeedback.ShearAmplifier

end

end OAI.MathematicalPhysics.NavierStokes
