module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Leading wall geometry

The pole-reaching wall bundles (W in this implementation of ADS rgeo).
Work on one copy in the north; time runs toward the future. In the
limit we follow great circles with closest approach (turn) at colatitude
`a`. Rescaled radial position R follows a hyperbolic equation. We shoot
with *strictly positive* radial velocity at the turn. There's a tradeoff:

* A small wall velocity works well for communication with previous
  bundles. Also we want it, and the radial position, to be similar on
  the two walls.
* We need a meridian chart (even after going a long way on **both**
  sides), and must tune the apertures from one wall to the other.
  Additionally, there's a waist condition for transport of the zeroth
  and first radial moments in the polar cap: we want the leftover cap,
  in the relevant thin band, to have *one* narrowest section and
  to broaden monotonically on both sides.

We use a steep linear velocity profile on a narrow aperture, essentially
the same on both copies. Note that we stagger both the radial position
and the aperture; this serves for the waist condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

/-- The two wall copies in a single hemisphere. In northern formulas,
the plus wall is the one moving westwards at the turn. -/
inductive Copy
  | plus
  | minus
deriving DecidableEq, Inhabited

class Ops (A : Type) where
  sin : A → A
  cos : A → A
  sh : A → A
  ch : A → A
  sqrt : A → A
  rise : A → A

instance : Ops ℝ := ⟨Real.sin, Real.cos, Real.sinh, Real.cosh, Real.sqrt, Real.smoothTransition⟩

instance [Zoom] : Ops K where
  sin := K.sin
  cos := K.cos
  sh x := (x.exp - (-x).exp) / 2
  ch x := (x.exp + (-x).exp) / 2
  sqrt := K.sqrt
  rise := K.smoothTransition

open Ops

variable {A : Type} [Field A] [Ops A]

def Copy.sign (w : Copy) : A :=
  if w = .plus then 1 else -1

/-- Target lower aperture bound in colatitude. -/
def low (p : A) (w : Copy) :=
  0.25 * p + if w = .minus then p ^ 18 else 0

def high (p : A) (w : Copy) :=
  p + if w = .minus then p ^ 18 else 0

/-- R at the turn. -/
def tip (p : A) (w : Copy) :=
  0.116 - if w = .plus then p ^ 10 else 0

def vel (p a : A) :=
  0.0001 - a / sqrt p

/-- The circular value of R for this inclination. -/
def center (w : Copy) (a : A) :=
  w.sign * sin a

/-- Radial trajectory; `t` = angular time since turn. -/
def radial (p : A) (w : Copy) (a t : A) :=
  center w a + (tip p w - center w a) * ch t + vel p a * sh t

def radialDot (p : A) (w : Copy) (a t : A) :=
  (tip p w - center w a) * sh t + vel p a * ch t

/-- Meridian chart (first coordinate: 1 minus cosine of colatitude). -/
def meridian (p : A) (w : Copy) (a t : A) : A × A :=
  (1 - cos a * cos t, radial p w a t)

/-- Angular time at launch. Near aperture boundaries it has size
`ep / 0.0001`, so we get a displacement roughly `0.66 * ep` in R. -/
def hoist (p : A) (w : Copy) (a : A) :=
  w.sign * 6600 * (sqrt p * p)
    * (rise (10 * (a/p - 0.75)) - rise (50 * (0.38 - a/p)))

/-- For the upper roof in a world, find a point (when relevant)
on the top branch: lower aperture edge of wall minus, positive-time
side. Argument `V` is the absolute value of the cosine of colatitude.
A polar truncation only affects the result at radial heights ≈
`0.116` (to much better precision than polar-chord coverage). -/
def roof (p V : ℝ) : ℝ :=
  let a := low p .minus
  radial p .minus a
    (Real.arccos (min (1 - p^3) (max 0.39 (V / Real.cos a))))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
