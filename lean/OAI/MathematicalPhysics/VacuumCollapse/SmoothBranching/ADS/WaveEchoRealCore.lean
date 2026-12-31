module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionFG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Dirac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptySpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCm

/-!
# Real secular response (definitions)

ADS qecho, qres (real, as opposed to zoom, constructions). Our
spacetime for this construction is the closed `tube`, with compact
metric convention. Thus a metric variation here is `z²` times the
physical variation. `L` is the compact density linearization around
the AdS background; sources `F` have the contravariant-density
convention `L h = z⁴ F`. Unless otherwise indicated, equations
are only imposed on `tube`.

We use complex fields (and complex-linear solutions). Everything
commutes with conjugation, so one can work over the reals as well.

A priori there are obstructions to solving with periodic fields. We
work instead with *affine-periodic* ones, represented by a pair of
periodic fields:

* `u`, the periodic part;
* `k`, the increment per full cycle (time `2π`).

Thus `h(t) = u(t) + (t/2π) k(t)`, see `affine`.

`Echo.RealOps` is for the secular response maps themselves (as
opposed to their specifications). We use the canonical instances in
the assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Real ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate

namespace RSec

abbrev TDisk := V 4 → CM 4
abbrev TWall := cyl → CM 3
abbrev TWeyl := ESU → WCart.R4 ℂ

def affine (u k : TDisk) : TDisk :=
  fun x => u x + (x 0 / (2 * π)) • k x

def shiftT {A : Type*} (s : ℝ) (h : V 4 → A) : V 4 → A :=
  fun x => h (tx (x 0 + s) (sp x))

/-- Spatial orthogonal transformation. This formula applies
both for the metric and for the source (orthogonality!). -/
def rotate (O : Mat 3 3) (h : TDisk) : TDisk :=
  let M := Collar.border O
  let C := M.map Complex.ofReal
  fun x => Cᵀ * h (M *ᵥ x) * C

def invert : TDisk → TDisk := rotate (-1)

structure TGood (h : TDisk) : Prop where
  smooth : ContDiff ℝ ∞ h
  symm (x) : (h x).IsSymm
  per : shiftT (2 * π) h = h

structure TLocal (h : TDisk) : Prop where
  smooth (x) : x ∈ tube → ContDiffAt ℝ ∞ h x
  symm (x) : x ∈ tube → (h x).IsSymm
  per : Set.EqOn (shiftT (2 * π) h) h tube

def TNorm (n : ℕ) (h : TDisk) : ℝ :=
  ⨆ x ∈ tube, jnorm n h x

abbrev baseB : TDisk := FG.base ℂ

def volB (x : V 4) : ℂ :=
  (↑(Collar.factor (Collar.tail x)) : ℂ)^3

def L (h : TDisk) : TDisk :=
  WAction.dS Collar.z volB baseB h

/-- Wall value. -/
def wall (h : TDisk) : TWall :=
  fun p => FG.wall h p.1 p.2.val

/-- Wall cubic coefficient. -/
def corner (h : TDisk) : TWall :=
  fun p => FG.coef 3 h p.1 p.2.val

def Radial (h : TDisk) : Prop :=
  ∀ x ∈ tube, 9/10 < Collar.radius (Collar.tail x) → FG.RadialVar h x

def Clean (h : TDisk) : Prop :=
  ∀ t w, w ⬝ᵥ w = 1 → FG.CleanVar baseB h t w

/-- Fixed-wall solution class with FG expansion. Does not include
the equation. -/
structure Exact (h : TDisk) : Prop extends TGood h where
  radial : Radial h
  clean : Clean h
  fixed : wall h = 0

/-- Admissible interior source. -/
structure TCompatible (F : TDisk) : Prop extends TLocal F where
  div (x) : x ∈ tube → WAction.divB Collar.z baseB F x = 0

def wallShift {A : Type*} (s : ℝ) (f : cyl → A) : cyl → A :=
  fun p => f (p.1 + s, p.2)

/-- Admissible boundary source. -/
structure Drive (a : TWall) : Prop where
  smooth : Cm cyl ∞ a
  symm (p) : (a p).IsSymm
  per : wallShift (2 * π) a = a

end RSec

namespace Echo

open RSec

class RealOps where
  /-- Free metric representative, from Weyl data on the hemisphere. -/
  realFree : TWeyl → TDisk
  /-- Secular response to an interior source `F`, returning a pair
  `(u,k)` with `L (affine u k) = z⁴ F`. Both fields are `Exact` and
  in particular have zero wall value. -/
  realSec : TDisk → TDisk × TDisk
  /-- Secular response with no interior source and with prescribed
  wall value. -/
  realDrive : TWall → TDisk × TDisk

export RealOps (realFree realSec realDrive)

end Echo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
