module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The scalar plane-wave formula

Tools for the two-plane kernel in ADS qpack. We define all functions for real
arguments; only `r,s ≥ 0` are intended, and the logs (`f`, `l`) are used at
positive radii only.

`f r s` is the manuscript's `F(r²,s²)`. The plane formula here writes it with one
absolutely convergent integral, and trackable cutoffs even near an axis.

For the constant term in the diagonal (same-cell) interaction we use the
constant `eulerJ`, avoiding a separate identification with Euler's constant.

`Theory` collects results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Bessel

set_option autoImplicit false

@[expose] public section

noncomputable section

open Real MeasureTheory Set
open scoped Topology

/-- The Bessel function J₀. -/
def J (x : ℝ) : ℝ :=
  (∫ θ in 0..2*π, cos (x * cos θ)) / (2*π)

/-- The optical kernel. -/
def f (r s : ℝ) : ℝ :=
  (r^2 + s^2) * |log r - log s| - |r^2 - s^2|

def fWave (r s t : ℝ) : ℝ :=
  (J (t*r) * (s^2 - 4 * (1 - J (t*s)) / t^2) +
   J (t*s) * (r^2 - 4 * (1 - J (t*r)) / t^2)) / t

def fCut (T r s : ℝ) : ℝ := ∫ t in 0..T, fWave r s t

def lWave (r t : ℝ) : ℝ := (J (t*r) - 1) / t

def hWave (r t : ℝ) : ℝ := (J (t*r) - 1 + (t*r)^2/4) / t^3

def lCut (T r : ℝ) : ℝ :=
  (∫ t in 0..T, lWave r t) + log T

def hCut (T r : ℝ) : ℝ :=
  (∫ t in 0..T, hWave r t) - r^2/4 * log T

/-- Finite part at zero of ∫ J(t) dt/t. -/
def eulerJ : ℝ :=
  lCut 1 1 + ∫ t in Ioi 1, J t / t

def l (r : ℝ) : ℝ := eulerJ - log r

def h (r : ℝ) : ℝ := r^2/4 * (log r - eulerJ - 1)

/-- `|r+s e^{iθ}|`. -/
def rayLen (r s θ : ℝ) : ℝ := √(r^2 + s^2 + 2*r*s*cos θ)

class Theory : Prop where
  /-- Plane formula, ordinary (Bochner) integral. -/
  f_eq {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : f r s = ∫ t in Ioi 0, fWave r s t
  integrable_fWave {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IntegrableOn (fWave r s) (Ioi 0)
  continuous_fWave (r s : ℝ) : Continuous (fWave r s)

  f_split {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    f r s = s^2 * l r + r^2 * l s -
      4 * (h r + h s - 2 * ((∫ θ in 0..2*π, h (rayLen r s θ)) / (2*π)))
  fCut_split (T r s : ℝ) :
    fCut T r s = s^2 * lCut T r + r^2 * lCut T s -
      4 * (hCut T r + hCut T s - 2 * ((∫ θ in 0..2*π, hCut T (rayLen r s θ)) / (2*π)))
  lCut_error {T r : ℝ} (hT : 0 < T) (hr : 0 < r) : |lCut T r - l r| ≤ 20 / √(T*r)
  hasDerivAt_lCut {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    HasDerivAt (lCut T) ((J (T*r) - 1) / r) r
  hCut_error {T r : ℝ} (hT : 0 < T) (hr : 0 ≤ r) : |hCut T r - h r| ≤ 1 / T^2
  hCut_error_sub {T r s : ℝ} (hT : 0 < T) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |(hCut T r - h r) - (hCut T s - h s)| ≤ |r - s| / T
  continuous_h : Continuous h
  continuous_lWave : Continuous (Function.uncurry lWave)
  continuous_hWave : Continuous (Function.uncurry hWave)
  continuous_hCut (T : ℝ) : Continuous (hCut T)

  differentiable_J : Differentiable ℝ J
  differentiable_deriv_J : Differentiable ℝ (deriv J)
  ode_J (x : ℝ) : x * deriv (deriv J) x + deriv J x + x * J x = 0
  J_zero : J 0 = 1
  deriv_J_zero : deriv J 0 = 0
  J_neg (x : ℝ) : J (-x) = J x
  abs_J (x : ℝ) : |J x| ≤ 1
  abs_deriv_J (x : ℝ) : |deriv J x| ≤ 1
  taylor_J (x : ℝ) : |J x - 1 + x^2/4| ≤ x^4
  decay_J {x : ℝ} (hx : 0 < x) : |J x| ≤ 10 / √x
  decay_deriv_J {x : ℝ} (hx : 0 < x) : |deriv J x| ≤ 10 / √x
  J_eq_exp (a b : ℝ) :
    (J (√(a^2+b^2)) : ℂ) =
      (∫ θ in 0..2*π, Complex.exp (Complex.ofReal (a*cos θ + b*sin θ) * Complex.I)) / (2*π)
  J_mul (r s t : ℝ) :
    J (t*r) * J (t*s) =
      (∫ θ in 0..2*π, J (t * rayLen r s θ)) / (2*π)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Bessel
