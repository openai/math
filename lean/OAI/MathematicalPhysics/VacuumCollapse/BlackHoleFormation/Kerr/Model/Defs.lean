module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Stationary Kerr metric: definitions

Our estimates use a displacement parameter near zero (mass-one Schwarzschild).
The spin vector convention is specific angular momentum.
The metric coordinate gauge is horizon-penetrating, Boyer–Lindquist near the photon
region, and smooth hyperboloidal near null infinity. `g` is the *unphysical* metric.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false
noncomputable section

open SmoothBranching

open scoped Matrix

variable (p z : V 4) (r : ℝ)

/-- Mass. -/
def mass : ℝ := 1 + p 0

/-- Specific angular momentum. -/
def spin : V 3 := sp p

def spinSq : ℝ := spin p ⬝ᵥ spin p

/-- Outer horizon radius. -/
def rPlus : ℝ := mass p + Real.sqrt (mass p ^ 2 - spinSq p)

/-- Outer horizon value of `x`. -/
def xPlus : ℝ := (rPlus p)⁻¹

/-- Horizon angular velocity vector. -/
def omega : V 3 := (rPlus p ^ 2 + spinSq p)⁻¹ • spin p

/-- Surface gravity. -/
def kappa : ℝ := (rPlus p - mass p) / (rPlus p ^ 2 + spinSq p)

/-! The argument `r` in the following definitions is a compactified radial
coordinate value (typically `x z`), NOT the Boyer–Lindquist radius. -/

def A : ℝ := 1 + r ^ 2 * spinSq p

def D : ℝ := A p r - 2 * mass p * r

def P : ℝ := r ^ 2 * D p r

def μ : ℝ := spin p ⬝ᵥ ang z

def v : V 3 := spin p ⨯₃ ang z

def c : ℝ := x z * μ p z

def q : ℝ := 1 + c p z ^ 2

def θ (u : V 4) : ℝ := u 0 - v p z ⬝ᵥ fderiv ℝ ang z u

def δ (u : V 4) : V 3 :=
  fderiv ℝ ang z u - (x z ^ 2 / q p z * θ p z u) • v p z

/-- Metric formula supporting a general radial coordinate shift. -/
def gForm (s b : ℝ) (u w : V 4) : ℝ :=
  -(P p (x z) / q p z) * θ p z u * θ p z w +
  s * (θ p z u * fderiv ℝ x z w + θ p z w * fderiv ℝ x z u) +
  b * q p z * fderiv ℝ x z u * fderiv ℝ x z w +
  q p z * (δ p z u ⬝ᵥ δ p z w)

def gShift (s b : ℝ) : Mat 4 4 :=
  Matrix.of fun i j => gForm p z s b (Pi.single i 1) (Pi.single j 1)

def blend : ℝ :=
  Real.smoothTransition (6 - 25*r) - Real.smoothTransition (50*r - 18)

def s : ℝ := blend r * (1 - P p r)

def b : ℝ := blend r ^ 2 * (2 - P p r) + (1 - blend r ^ 2) / P p r

/-- Unphysical metric. -/
def g : Mat 4 4 := gShift p z (s p (x z)) (b p (x z))

/-- Convenient range of compactified radial coordinate. -/
def band : Set ℝ := Set.Ioo (-1/10) (9/10)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
