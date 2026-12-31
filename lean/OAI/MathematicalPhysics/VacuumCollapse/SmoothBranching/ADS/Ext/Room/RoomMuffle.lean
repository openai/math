module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Probe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferRaw

/-!
# Symmetric masks

Given an arbitrary function (say an indicator), we can muffle it:
replace it by a regular mask. We clip, take a continuous envelope
(so we need no measurability), then mollify. Two useful properties:

* Covariant; in particular a symmetry of the input on a neighborhood
  gives symmetry of the mask.
* Compatible with transfer. Taking any modeling input and muffling it
  models the mask at zoom.

This helps implement the cutoff operations of ADS (including rell).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

open Ultra ZoomCalc

namespace Muffle

/-- Continuous upper envelope of the clipped function.
Only a neighborhood matters, since at distance above
the bandwidth the quadratic penalty dominates. -/
def envelope (s : ℝ) (f : V 5 → ℝ) (x : V 5) : ℝ :=
  ⨆ u : V 5, min 1 (max 0 (f (x + s • u))) - ∑ i, u i ^ 2

end Muffle

/-- Clip the input into [0,1], then transition on scale `r`.
The filter with parameter zero is ordinary radial mollification. -/
def muffle (r : ℝ) (f : ℝ × V 4 → ℝ) (x : ℝ × V 4) : ℝ :=
  filterRaw 0 (fun _ => r / 100)
    (Muffle.envelope (r / 100) fun y => f (y 0, sp y))
    (tx x.1 x.2)

/-- Muffle at zoom. Use when `f` lifts and `r > 0`. -/
def muffleK [Zoom] (r : K) (f : Pin → K) : Pin → K :=
  Classical.epsilon fun m : Pin → K =>
    ∀ (ρ : Hy ℝ) (F : Hy (ℝ × V 4 → ℝ)), Reads r ρ → Models f F → Models m (muffle ρ F)

namespace Muffle

/-- API at zoom. -/
structure Laws [Zoom] (r : K) (f : Pin → K) : Prop where
  regular {w : ℝ} : Low w r → UniformZ w (muffleK r f)
  range (x : Pin) : muffleK r f x ∈ Set.Icc 0 1
  constant {x : Pin} {a : K} : a ∈ Set.Icc 0 1 →
    (∀ y, Cart.size (y - x) ≤ r → f y = a) →
    muffleK r f x = a
  mono {g : Pin → K} {x y : Pin} : Lifts g →
    (∀ u, Cart.size u ≤ r → f (x + u) ≤ g (y + u)) →
    muffleK r f x ≤ muffleK r g y
  shift {g : Pin → K} {x y : Pin} : Lifts g →
    (∀ u, Cart.size u ≤ r → f (x + u) = g (y + u)) →
    muffleK r f x = muffleK r g y
  rotate {g : Pin → K} {x y : Pin} (z : K) : Lifts g →
    (∀ u, Cart.size u ≤ r → f (x + u) = g (y + (u.1, AxK.rot z u.2))) →
    muffleK r f x = muffleK r g y
  reverse {g : Pin → K} {x y : Pin} {s : K} : Lifts g → |s| = 1 →
    (∀ u, Cart.size u ≤ r → f (x + u) = g (y + (s * u.1, AxK.rev u.2))) →
    muffleK r f x = muffleK r g y

class Theory : Prop where
  laws [Zoom] {r : K} {f : Pin → K} : 0 < r → Lifts f → Laws r f
  models [Zoom] {r : K} {f : Pin → K} {ρ : Hy ℝ} {F : Hy (ℝ × V 4 → ℝ)} :
    0 < r → Reads r ρ → Models f F → Models (muffleK r f) (muffle ρ F)

export Theory (laws models)

end Muffle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
