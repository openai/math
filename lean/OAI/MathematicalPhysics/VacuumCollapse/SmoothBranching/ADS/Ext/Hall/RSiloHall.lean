module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Bus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Ann

/-!
# Geometry of the compact iterations (arena vocabulary)

A `Hall` describes the geometric extent of the test region, *not* the
many internal apertures of the packets. One per lane (main iteration,
private disk iterations). We can also use the same description already
in preliminary stationary work.

Coordinates are Cartesian in core units. Time future (orientation
of the exterior construction), last spatial coordinate along axis.
We use a spatial covector formulation of ADS (localizing
to a slightly larger neighborhood than is needed finally).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

/-- Compact test arena data. Description over either scalars, real or
zoom field. -/
structure Hall (R : Type) where
  lane : Stage.Lane
  /-- The `d` of the current world. -/
  d : R
  h : R
  /-- Photon width. -/
  s : R
  /-- Core scale. -/
  m : R
  ann : T.Glide.Ann R
  /-- Satellite exclusion function (+ on omitted side). -/
  off : (Fin 4 → R) → R
  /-- Aperture for the final directional tests. -/
  eta : R
  /-- Axial order for residual symmetry. -/
  mz : R

namespace Hall

/-- For the definitions over both scalars. -/
class Scalar (R : Type) where
  sqrt : R → R
  real : ℝ → R

instance : Scalar ℝ := ⟨Real.sqrt, id⟩

instance [Zoom] : Scalar K := ⟨K.sqrt, K.real⟩

variable {F : Type} [Field F] [LinearOrder F] [Scalar F] (a : Hall F)

/-- Annulus level. -/
def level (X : Fin 4 → F) : F :=
  a.ann.level X

/-- Cosmological constant in core units. -/
def lam : F := -3 * a.m ^ 2

def spatialPart (X : Fin 4 → F) (i : Fin 3) : F := X i.succ

def length (ξ : Fin 3 → F) : F := Scalar.sqrt (ξ ⬝ᵥ ξ)

/-- Ordinary radius. -/
def radius (X : Fin 4 → F) : F := length (spatialPart X)

/-- Rescaled radial displacement. -/
def R (X : Fin 4 → F) : F :=
  (radius X - 3) / a.s

/-- For the main lane: together with `level`, used to define test
arenas (`floor` bounded above, `level` bounded below). -/
def floor (X : Fin 4 → F) : F :=
  max (|radius X - 3| * 4 - 1) (a.off X)

/-- Angular momentum about the axis. -/
def pPhi (X : Fin 4 → F) (ξ : Fin 3 → F) : F :=
  X 1 * ξ 1 - X 2 * ξ 0

/-- Radial direction cosine. -/
def radial (X : Fin 4 → F) (ξ : Fin 3 → F) : F :=
  (spatialPart X ⬝ᵥ ξ) / (radius X * length ξ)

/-- Inclination (limiting pitch convention). -/
def inclination (X : Fin 4 → F) (ξ : Fin 3 → F) : F :=
  -(pPhi X ξ) / (radius X * length ξ)

/-- Aperture signal for the union N ∪ D of directional tests, with
`R₀ = 1 / 200`. -/
def signal (X : Fin 4 → F) (ξ : Fin 3 → F) : F :=
  let c := inclination X ξ
  max (|radial X ξ| / a.s)
    (min |a.R X - c| (max |a.R X - 1 / 200| (1 - |c|)))

def Cone (μ : F) (X : Fin 4 → F) (ξ : Fin 3 → F) : Prop :=
  ξ ≠ 0 ∧ a.signal X ξ ≤ μ

/-- Final aperture as arena scalar. -/
def aperture : F := a.eta

/-! ## Testing through the step

Common spatial and angular test boundaries (`Scan`, `coneWidth`).
Use with `X` of the generation in question and θ roughly between
zero and one (margins shrinking as θ increases). The small level
boundary retracts as we go to the next generation while the outer
and directional boundaries settle down from above.
-/

def rim (X θ : F) : F := 1 / 20 + (2 - θ) / X

def coneWidth (X θ : F) : F := a.aperture + (2 - θ) / X

variable [Request] [Design]

def collar (X : F) : F := ((X ^ c 63)⁻¹)^2

def front (X θ : F) : F := (1 + θ/2) * (collar X / 1000000)

def Scan (X θ : F) (z : Fin 4 → F) : Prop :=
  front X θ ≤ a.level z ∧ (a.lane = .main → a.floor z ≤ rim X θ)

end Hall

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
