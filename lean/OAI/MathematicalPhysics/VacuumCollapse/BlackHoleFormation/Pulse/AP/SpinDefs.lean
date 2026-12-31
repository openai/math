module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Base
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Spin fields

Representation of the oriented frame bundle via nonzero complex pairs (Hopf).
An angle is `n u` on the unit sphere where `u : Q`, `u ≠ 0`.
All derivatives on this bundle are ordinary Fréchet derivatives on the open set.
Homogeneous lifts to this set avoid any derivative API for submanifolds.

The angular dyad is normalized as `z = (e¹ + i e²) / √2`, with
dual `Z = (e₁ - i e₂) / √2`. Under frame change `u ↦ c • u`, `z` transforms by
`rot c = c / conj c`. A field has spin k if its value transforms by `rot c ^ k`.
The horizontal derivative `eth` along `Z` then **lowers** spin. `ethBar` raises spin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Complex (I)
open scoped ComplexConjugate

def rot (c : ℂ) : ℂ := c / conj c

def Spin (k : ℤ) (f : Q → ℂ) : Prop :=
  ∀ (c : ℂ) (u : Q), c ≠ 0 → u ≠ 0 → f (c • u) = rot c ^ k * f u

/-- Rotational invariance. -/
def SpinZero {α : Type*} (f : Q → α) : Prop :=
  ∀ (c : ℂ) (u : Q), c ≠ 0 → u ≠ 0 → f (c • u) = f u

def horiz (u : Q) : Q := (-conj u.2 / 2, conj u.1 / 2)

def eth (f : Q → ℂ) (u : Q) : ℂ :=
  (fderiv ℝ f u (horiz u) - I * fderiv ℝ f u (I • horiz u)) / (Real.sqrt 2 : ℂ)

def ethBar (f : Q → ℂ) (u : Q) : ℂ :=
  (fderiv ℝ f u (horiz u) + I * fderiv ℝ f u (I • horiz u)) / (Real.sqrt 2 : ℂ)

def qsq (u : Q) : ℝ := Complex.normSq u.1 + Complex.normSq u.2

/-- Angle, a unit vector. -/
def n (u : Q) : Fin 3 → ℝ :=
  (qsq u)⁻¹ • ![Complex.normSq u.1 - Complex.normSq u.2,
                 2 * (conj u.1 * u.2).re,
                 2 * (conj u.1 * u.2).im]

def eOne (u : Q) : Fin 3 → ℝ := fderiv ℝ n u (horiz u)
def eTwo (u : Q) : Fin 3 → ℝ := fderiv ℝ n u (I • horiz u)

/-- Round complex dyad `z` acting on an ambient vector; zero on normals. -/
def dyad (u : Q) (X : Fin 3 → ℝ) : ℂ :=
  (Complex.ofReal (eOne u ⬝ᵥ X) + I * Complex.ofReal (eTwo u ⬝ᵥ X)) / (Real.sqrt 2 : ℂ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
