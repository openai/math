module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Bessel.Bessel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs

/-!
# Plane kernels in the zoom field

We can work with the truncated real plane formula, using integrals over K.
Only use nonnegative radii and **positive** cutoff T.

The cutoff makes plane terms tractable for liftability and regularity, while
agreeing exactly (including subprincipal behavior) on many matrix elements.
In particular, consider a log kernel in a two-plane, integrated against a smooth
packet. With the cutoff the integral actually becomes stationary at large T, by
Fourier support.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Plane

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-- The Bessel function J₀. -/
def J (x : K) : K :=
  (∫ᶻ θ in 0..2*K.pi, K.cos (x * K.cos θ)) / (2*K.pi)

/-- The optical kernel. -/
def f (r s : K) : K :=
  (r^2 + s^2) * |K.log r - K.log s| - |r^2 - s^2|

def fWave (r s t : K) : K :=
  (J (t*r) * (s^2 - 4 * (1 - J (t*s)) / t^2) +
   J (t*s) * (r^2 - 4 * (1 - J (t*r)) / t^2)) / t

def fCut (T r s : K) : K := ∫ᶻ t in 0..T, fWave r s t

def lWave (r t : K) : K := (J (t*r) - 1) / t

def hWave (r t : K) : K := (J (t*r) - 1 + (t*r)^2/4) / t^3

def lCut (T r : K) : K :=
  (∫ᶻ t in 0..T, lWave r t) + K.log T

def hCut (T r : K) : K :=
  (∫ᶻ t in 0..T, hWave r t) - r^2/4 * K.log T

def eulerJ : K := K.real Bessel.eulerJ

def l (r : K) : K := eulerJ - K.log r

def h (r : K) : K := r^2/4 * (K.log r - eulerJ - 1)

/-- `|r+s e^{iθ}|`. -/
def rayLen (r s θ : K) : K := K.sqrt (r^2 + s^2 + 2*r*s*K.cos θ)

/-- Truncated log kernel. -/
def logCut (T r : K) : K := eulerJ - lCut T r

/-- Adjusted cutoff for exact pairing. -/
def hSharp (T r : K) : K := hCut T r - 1 / (2*T^2)

/-- Normalized optical symbol with cutoff T. -/
def symbolCut (T : K) (Z W : Zond) : K :=
  fCut T (twX Z W).abs (twY Z W).abs / 2

/-- Take the cutoff to infinity. We only use this where the price limit exists. -/
def atInfinity {A : Type} [Nonempty A] [Sub A] [Prices A] (F : K → A) : A :=
  Classical.epsilon (LimZ Filter.atTop F)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Plane
