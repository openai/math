module

public import Mathlib.Algebra.Algebra.Rat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Time
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionCore

/-!
# Boundary terms for ordinary hypersurfaces

Cf. ADS qscreen, work at the inner boundary. Local identities for
the surface momentum `mom` and the Gibbons-Hawking-York term in
the action. Normalization: twice the momentum, matching the EE
convention (`EE.density` has factor 2).

* All the fields are ordinary (no conformal weights here).
* `ξ` is the conormal one-form, **not normalized**. E.g., take it
  to be the differential of radius on a collar; then `area` is
  the surface volume density, still in ambient coordinates (the
  coefficient multiplying coordinate volume divided by `ξ`). Take
  `ξ` pointing **outward** as a covector.
* In the identities, `ξ` is closed and non-null (no sign assumptions).
  Except for formulas with the unit normalization, we also allow
  complex fields.
* Sign: the conormal momentum `mom` scales by a signed factor
  with `ξ`. The curvature `mean` is the trace of `∇(ξ/|ξ|)`
  against the inverse tangential metric.
* Counterterm to `EE.lagr`: add `-4μ t`, with `μ` the volume
  density and `t = meanNum` the conormal mean curvature with
  no length normalization. In fact
  `ξ⋅Θ = 4 δ(μ t) + mom:δg + ∂⋅(tangential current)`.

Contract: `ADS.WAction.Skin.Theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.Skin

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cal Ext Filter
open Ext.EE.Spot
open scoped Matrix

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]

section Generic

variable [Field F] [Field E] [Algebra F E] [Algebra ℚ E]
variable [Streets F] [Spots F E]

local notation "V" => ι → F
local notation "C" => ι → E
local notation "M" => Matrix ι ι E

variable (μ : (ι → F) → E) (g : Tensor ι F E) (ξ : (ι → F) → ι → E)
variable (h k : Tensor ι F E) (x : ι → F)

/-- Conormal raised to vector. -/
def w : C :=
  (g x)⁻¹ *ᵥ ξ x

def lsq : E :=
  ξ x ⬝ᵥ w g ξ x

/-- Tangential cometric. -/
def tangent : M :=
  let v := w g ξ x
  (g x)⁻¹ - (lsq g ξ x)⁻¹ • Matrix.vecMulVec v v

/-- Full derivative `∇ξ`. -/
def second : M :=
  Matrix.of (nablaCov g ξ x)

def meanNum : E :=
  EE.pair (tangent g ξ x) (second g ξ x)

/-- Surface momentum, with factor 2. -/
def mom : M :=
  let P := tangent g ξ x
  (2 * μ x) • (P * second g ξ x * P - meanNum g ξ x • P)

/-- Corner current (tangential). -/
def corner : C :=
  (2 * μ x) • ((tangent g ξ x * h x) *ᵥ w g ξ x)

/-- Metric and surface conditions. -/
structure Good : Prop where
  metric : IsMetricAt g x
  nice : niceV ξ x
  closed : ∀ᶠ y in hood x, (Jac ξ y).IsSymm
  nonnull : lsq g ξ x ≠ 0

/-! ### Variations -/

def dVol : E :=
  EE.linVol (μ x) (g x)⁻¹ (h x)

def dTangent : M :=
  EE.linInv (tangent g ξ x) (h x)

def dWVec : C :=
  EE.linInv (g x)⁻¹ (h x) *ᵥ ξ x

def dSecond : M :=
  Matrix.of fun i j => -∑ a, linChrist g h x a i j * ξ x a

def dMeanNum : E :=
  EE.pair (dTangent g ξ h x) (second g ξ x) +
  EE.pair (tangent g ξ x) (dSecond g ξ h x)

def dMom : M :=
  let P := tangent g ξ x
  let P' := dTangent g ξ h x
  let B := second g ξ x
  mom (dVol μ g h) g ξ x +
    (2 * μ x) • (P' * B * P + P * dSecond g ξ h x * P + P * B * P'
      - dMeanNum g ξ h x • P - meanNum g ξ x • P')

/-- Variation along `h`, fixed `k`. -/
def dCorner : C :=
  corner (dVol μ g h) g ξ k x +
    (2 * μ x) • ((dTangent g ξ h x * k x) *ᵥ w g ξ x +
      (tangent g ξ x * k x) *ᵥ dWVec g ξ h x)

/-- Coordinate divergence, suitable for a vector density. -/
def divergence (v : V → C) (x : V) : E :=
  ∑ i, D i (fun y => v y i) x

/-! ### Contract, general part -/

/-- Facts for a single surface and volume, at one point. -/
structure Facts : Prop where
  symm : (mom μ g ξ x).IsSymm
  tan : mom μ g ξ x *ᵥ ξ x = 0
  d_symm {h : Tensor ι F E} : SymAt h x → (dMom μ g ξ h x).IsSymm
  d_tan (h : Tensor ι F E) : dMom μ g ξ h x *ᵥ ξ x = 0
  corner_tan (h : Tensor ι F E) : ξ x ⬝ᵥ corner μ g ξ h x = 0
  dCorner_tan (h k : Tensor ι F E) : ξ x ⬝ᵥ dCorner μ g ξ h k x = 0
  boundary {h : Tensor ι F E} :
    SymAt h x →
    ξ x ⬝ᵥ EE.Spot.boundary μ g h x =
      4 * (dVol μ g h x * meanNum g ξ x + μ x * dMeanNum g ξ h x) +
      EE.pair (mom μ g ξ x) (h x) +
      divergence (corner μ g ξ h) x
  green_general {h k : Tensor ι F E} :
    SymAt h x → SymAt k x →
    ξ x ⬝ᵥ green μ g h k x =
      EE.pair (dMom μ g ξ h x) (k x) - EE.pair (dMom μ g ξ k x) (h x) +
      divergence (dCorner μ g ξ h k - dCorner μ g ξ k h) x
  green_gaussian {h k : Tensor ι F E} :
    SymAt h x → SymAt k x →
    (∀ᶠ y in hood x, h y *ᵥ w g ξ y = 0) →
    (∀ᶠ y in hood x, k y *ᵥ w g ξ y = 0) →
    ξ x ⬝ᵥ green μ g h k x =
      EE.pair (dMom μ g ξ h x) (k x) - EE.pair (dMom μ g ξ k x) (h x)
  codazzi {Y : V → C} :
    niceV Y x → ξ x ⬝ᵥ Y x = 0 → ∀ Λ : E,
    EE.pair (mom μ g ξ x) (lieCov Y g x) +
        2 * (ξ x ⬝ᵥ ((density Λ μ g x * g x) *ᵥ Y x)) =
      2 * divergence (fun y => (mom μ g ξ y * g y) *ᵥ Y y) x

end Generic

section Real

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable [Streets F] [Spots F F]

local notation "V" => ι → F
local notation "G" => Tensor ι F F

section
variable (μ : (ι → F) → F) (g : Tensor ι F F) (ξ : (ι → F) → (ι → F)) (h : Tensor ι F F) (x : ι → F)

def unitLen : F :=
  Cal.rt (lsq g ξ x)

def area : F :=
  μ x * unitLen g ξ x

def mean : F :=
  meanNum g ξ x / unitLen g ξ x

def dArea : F :=
  area μ g ξ x / 2 * EE.pair (tangent g ξ x) (h x)

def dMean : F :=
  dMeanNum g ξ h x / unitLen g ξ x -
    mean g ξ x / 2 * ((ξ x ⬝ᵥ dWVec g ξ h x) / lsq g ξ x)

end

/-! ### Contract, real variations and covariance -/

/-- Surface variations in a real metric family. -/
structure Vary (g : F → G) (ξ : V → V) (h : G) (s : F) (x : V) : Prop where
  area_dot :
    dot (fun t => area (vol (g t)) (g t) ξ x) s = dArea (vol (g s)) (g s) ξ h x
  mean_dot :
    dot (fun t => mean (g t) ξ x) s = dMean (g s) ξ h x
  meanNum_dot :
    dot (fun t => meanNum (g t) ξ x) s = dMeanNum (g s) ξ h x
  tangent_dot :
    dotM (fun t => tangent (g t) ξ x) s = dTangent (g s) ξ h x
  mom_dot :
    dotM (fun t => mom (vol (g t)) (g t) ξ x) s = dMom (vol (g s)) (g s) ξ h x

/-- The pulled back conormal equals `b • η` at `x`, and likewise
for the tangential block of its first derivative. Such a condition
just compares second-order jets of hypersurfaces. -/
structure Touch (ξ η φ : V → V) (b : F) (x : V) : Prop where
  value : (Jac φ x)ᵀ *ᵥ ξ (φ x) = b • η x
  deriv {v w : V} : η x ⬝ᵥ v = 0 → η x ⬝ᵥ w = 0 →
    v ⬝ᵥ (Jac (fun y => (Jac φ y)ᵀ *ᵥ ξ (φ y)) x *ᵥ w) =
      b * (v ⬝ᵥ (Jac η x *ᵥ w))

/-- Change of surface data for a pulled back (and constantly
rescaled) metric. -/
structure Covariance (g g' : G) (ξ η : V → V)
    (x y : V) (A : Matrix ι ι F) (c b : F) : Prop where
  tangent_eq : A * tangent g' η x * Aᵀ = (c^2)⁻¹ • tangent g ξ y
  area_eq : area (vol g') g' η x =
    |A.det| * c^(Fintype.card ι) / (c*b) * area (vol g) g ξ y
  mean_eq : mean g' η x = mean g ξ y / c
  mom_eq : A * mom (vol g') g' η x * Aᵀ =
    (|A.det| * c^(Fintype.card ι) / (c^4*b)) • mom (vol g) g ξ y

end Real

class Theory : Prop where
  facts
    {ι F E : Type} [Fintype ι] [DecidableEq ι]
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Streets F] [Spots F F] [City F] [Laws F F]
    [Field E] [Algebra ℚ E] [Algebra F E] [Spots F E] [Laws F E]
    {μ : (ι → F) → E} {g : Tensor ι F E} {ξ : (ι → F) → ι → E} {x : ι → F} :
    Good g ξ x → IsVolumeAt g μ x →
    Facts μ g ξ x
  vary
    {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Streets F] [Spots F F] [City F] [Laws F F]
    {g : F → Tensor ι F F} {ξ : (ι → F) → ι → F} {s : F} {x : ι → F} :
    Good (g s) ξ x →
    niceJointM g s x →
    (∀ᶠ t in hoodAt s, (g t x).IsSymm) →
    Vary g ξ (fun y => dotM (fun t => g t y) s) s x
  area_lie
    {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Streets F] [Spots F F] [City F] [Laws F F]
    {μ : (ι → F) → F} {g : Tensor ι F F} {ξ Y : (ι → F) → ι → F} {x : ι → F} :
    Good g ξ x → IsVolumeAt g μ x →
    niceV Y x → ξ x ⬝ᵥ Y x = 0 →
    dArea μ g ξ (lieCov Y g) x =
      divergence (fun y => area μ g ξ y • ((tangent g ξ y * g y) *ᵥ Y y)) x
  covariance
    {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Streets F] [Spots F F] [City F] [Laws F F]
    {g g' : Tensor ι F F} {ξ η φ : (ι → F) → ι → F}
    {x : ι → F} {c b : F} :
    Good g ξ (φ x) →
    niceV η x → niceV φ x → (Jac φ x).det ≠ 0 → 0 < c → 0 < b →
    (∀ᶠ y in hood x, g' y = c^2 • ((Jac φ y)ᵀ * g (φ y) * Jac φ y)) →
    Touch ξ η φ b x →
    Covariance g g' ξ η x (φ x) (Jac φ x) c b

export Theory (facts vary area_lie covariance)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.Skin
