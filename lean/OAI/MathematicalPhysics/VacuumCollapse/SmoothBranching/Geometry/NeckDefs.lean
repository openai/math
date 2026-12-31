module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.TubeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Ideal neck metric

The leading comparison model in the E neck, both smooth-horizon
and creased designs (Ac3, Xc1). Everything here is stationary.
The model's clock is shrinking scaled time T (negative of a small
positive multiple of chamber time). It has characteristic slices.
We switch to spacelike slices by a mild tilt.

`Neck` contains fixed controls. `Neck.metric C s w`: radial
normalization C, homotopy parameter s, tuning parameter w.
Homotopy s=0 is a spherical model; tangency design (`Tuned`) at s=1,w=0.

We also define general changes of clock for connecting slices.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open Set Filter Bichar
open scoped Topology ContDiff

namespace Clock

def read (ν : ℝ) (φ : V 3 → ℝ) (z : V 4) : V 4 :=
  tx (ν * z 0 + φ (sp z)) (sp z)

def back (ν : ℝ) (φ : V 3 → ℝ) (g : Met) : Met :=
  Coord.pullback (read ν φ) g

/-- Change of slicing from g in current coordinates to g' in
the new clock, preserving spatial coordinates. -/
structure Link (ν : ℝ) (φ : V 3 → ℝ) (g g' : Met) (a b : ℝ) : Prop where
  pos : 0 < ν
  cd (x : V 3) : rad x ∈ Icc a b → ContDiffAt ℝ 3 φ x
  steady : SteadyMetric g
  steady' : SteadyMetric g'
  setup : Setup g a b
  setup' : Setup g' a b
  metric (z) : z ∈ shell a b → ∀ᶠ y in 𝓝 z, ∃ c : ℝ, 0 < c ∧ g y = c • back ν φ g' y

end Clock

namespace Neck

def X (C : ℝ) (y : V 3) : ℝ := -C * (rad y - 0.17)
def north : V 3 := Pi.single 2 1

def locus (δ : ℝ) : Set (V 3) :=
  {x | |rad x - 0.17| ≤ 0.001 ∧ rad (angle x - north) ≤ δ}

def tilt (C ε : ℝ) (g : Met) : Met :=
  Clock.back (-1) (fun y => -ε * X C y) g

end Neck

@[ext]
structure Neck where
  c : ℝ
  k : V 3 → ℝ
  F : V 3 → ℝ
  B : V 3 → V 3
  deriving Inhabited

namespace Neck

variable (n : Neck)

def u (s : ℝ) : ℝ := (1-s) / Real.sqrt n.c

def K (s : ℝ) (θ : V 3) : ℝ := s*n.k θ + 2*(1-s)*Real.sqrt n.c

def potential (s w X : ℝ) (θ : V 3) : ℝ :=
  n.c*(X - n.u s)^2 + n.K s θ * (X - n.u s) + s*n.F θ + s*w

def dX (C : ℝ) (y v : V 3) : ℝ := -C * (angle y ⬝ᵥ v)
def dθ (y v : V 3) : V 3 := fderiv ℝ angle y v

def form (C s w : ℝ) (y : V 3) (v v' : V 4) : ℝ :=
  2*n.potential s w (X C y) (angle y) * v 0 * v' 0 -
    (v 0 * dX C y (sp v') + v' 0 * dX C y (sp v)) +
    ((dθ y (sp v) + (s*v 0) • n.B (angle y)) ⬝ᵥ
      (dθ y (sp v') + (s*v' 0) • n.B (angle y)))

/-- Model metric `2P dT² - 2dT dX + |dθ + s B dT|²`. -/
def metric (C s w : ℝ) : Met :=
  fun z i j => n.form C s w (sp z) (Pi.single i 1) (Pi.single j 1)

/-- Parameters H: overall bound, δ: angular cap, creased flag. -/
structure Valid (H δ : ℝ) (creased : Bool) : Prop where
  size : 1 ≤ H
  radius : δ ∈ Ioc 0 1
  c : n.c ∈ Icc 0.2 0.3
  k_cd (θ : V 3) : rad θ = 1 → ContDiffAt ℝ ∞ n.k θ
  F_cd (θ : V 3) : rad θ = 1 → ContDiffAt ℝ ∞ n.F θ
  B_cd (θ : V 3) : rad θ = 1 → ContDiffAt ℝ ∞ n.B θ
  k (θ : V 3) : rad θ = 1 → n.k θ ∈ Icc 0 H
  F (θ : V 3) : rad θ = 1 → n.F θ ∈ Icc 0 H
  B (θ : V 3) : rad θ = 1 → rad (n.B θ) ≤ H
  tang (θ : V 3) : rad θ = 1 → θ ⬝ᵥ n.B θ = 0
  -- closed
  flat : creased = false → ∀ θ, rad θ = 1 → n.F θ = 0
  -- creased
  untilted : creased = true → ∀ θ, rad θ = 1 → n.k θ = 0
  -- shared Lyapunov
  lyap (θ : V 3) : rad θ = 1 → n.F θ = 0 →
    θ ≠ north → (creased = true ∨ θ ≠ -north) → n.B θ 2 < 0

/-- Pin design for tangency (and in the smooth case a nondegenerate
south sink bunched for graph order J). Separate so we can also scale
and propagate optics for other choices at the poles. -/
structure Tuned (H δ : ℝ) (creased : Bool) (J : ℕ) : Prop extends n.Valid H δ creased where
  cap (θ : V 3) : rad θ = 1 → rad (θ - north) ≤ δ →
    n.k θ = 0 ∧ n.F θ = 0 ∧ n.B θ = θ 2 • θ - north
  south : creased = false → 1 ≤ n.k (-north) ∧ n.B (-north) = 0
  south_D : creased = false → ∃ d : ℝ, 0 < d ∧ (J+5)*d < 1 ∧
    ∀ v : V 3, v 2 = 0 → fderiv ℝ n.B (-north) v = (-d) • v

end Neck

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
