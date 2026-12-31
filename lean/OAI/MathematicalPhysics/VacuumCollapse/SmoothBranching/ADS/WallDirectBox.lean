module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere

/-!
# Asymptotically flat seeds for the reflecting experiment

Definitions per ADc1. The end is marked by horizontal Schwarzschild
data in isotropic coordinates. A window is supplied by a compact temporal
conformal box, not by any assumptions on a far future. Earlier retarded
times in the static wedge need no larger bulk test. See the radiation
definitions for the angular calibration and windows of retarded time.

Conventions to specify "as in Zc3.3" etc precisely: we bend with the fixed
radial template `Static.bend`, starting sufficiently far into the exact
static end (the radius can still depend on the box). A generating family
of static bends suffices: moving a bend farther out simply adds a region
of the static wedge. We use a Cartesian presentation with bottom at time
zero; spacetime fields are required on a neighborhood and already aligned
on a neighborhood of the bent part of the bottom, in `Quiet` normalization.
Time coordinate on the box increases **away** from the seed, i.e. in reversed
orientation on the quiet box.

The quiet box goes to a regular vertex; a future window box goes to
a spacelike top beyond the test cut. We also define a high-finite-order
version for a fold, using a band of *null* exits spanning from bottom to
Scri, for the singular experiment (ADk).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff

/-- Raw marked seed: vacuum and static-end conditions in `AFSeed.Static`. -/
structure AFSeed where
  d : Data
  R : ℝ

structure AFSeed.Static (s : AFSeed) : Prop extends s.d.SmoothVac where
  radius : 20000 < s.R
  tail : ∀ x, s.R ≤ rad x → s.d x = Data.schwarzschild 1 x

/-- A compact conformal box. Different fields are used depending
on whether there is a vertex, a spacelike top or a null band. -/
structure Box where
  K : Set (V 4)
  R : ℝ
  c : Cartan.Cap
  v : V 4
  w : V 4 → ℝ
  a : ℝ

namespace Box

variable (b : Box)

/-- Quiet past with regular vertex. -/
def Past (d : Data) : Prop :=
  Quiet.Past ∞ 1 b.R (fun x => (d.h x, -d.k x)) b.c b.K b.v ∧ Quiet.Aligned 1 b.R b.c

/-- Shape conditions for a regular future window (no vertex). -/
structure TopShape : Prop where
  compact : IsCompact b.K
  local_iff {p} : p ∈ b.K →
    ∀ᶠ q in 𝓝 p, q ∈ b.K ↔ 0 ≤ q 0 ∧ 0 ≤ b.c.Ω q ∧ 0 ≤ b.w q
  scri {p} : p ∈ b.K → b.c.Ω p = 0 → Quiet.Outflow b.c b.c.Ω p
  smooth {p} : p ∈ b.K → ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ b.w q
  top {p} : p ∈ b.K → b.w p = 0 →
    0 < p 0 ∧ 0 < Coord.gradUp b.c.g b.w p 0 ∧
      bil (b.c.g p) (Coord.gradUp b.c.g b.w p) (Coord.gradUp b.c.g b.w p) < 0
  bottom {x} : tx 0 x ∈ b.K ↔ rad x ≤ 10 * b.R

/-- Box for a regular future window. -/
def Future (d : Data) : Prop :=
  Quiet.Leg ∞ 1 b.R d b.c b.K ∧ Quiet.Aligned 1 b.R b.c ∧ b.TopShape

/-- Box from a fold. There is a band of exits `0 ≤ w ≤ a`;
`w = a` marks the horizon; its section on the bottom is prescribed. -/
structure Fold (k : ℕ∞ω) (d : Data) (sec : sph 2 → ℝ) : Prop where
  leg : Quiet.Leg k 1 b.R d b.c b.K
  aligned : Quiet.Aligned 1 b.R b.c
  shape : Quiet.FutureShape k b.c b.K b.w b.a
  a_pos : 0 < b.a
  sec_size : ∀ θ, sec θ ∈ Ioo 0 b.R
  sec_cd : Cd (sph 2) line k sec
  bottom (θ : sph 2) {r : ℝ} : 0 ≤ r →
    (tx 0 (r • θ.1) ∈ b.K ∧ b.a ≤ b.w (tx 0 (r • θ.1)) ↔
      r ∈ Icc (sec θ) (10 * b.R))
  sec_mark (θ : sph 2) {r : ℝ} : 0 ≤ r →
    (tx 0 (r • θ.1) ∈ b.K ∧ b.w (tx 0 (r • θ.1)) = b.a ↔ r = sec θ)

end Box

def AFSeed.Quiet (s : AFSeed) (b : Box) : Prop :=
  b.Past s.d ∧ s.R ≤ b.R

def AFSeed.Test (s : AFSeed) (b : Box) : Prop :=
  b.Future s.d ∧ s.R ≤ b.R

/-- Admissible seed in the tangent theorem: unit-mass exact static end,
smooth vacuum with quiet past. -/
def AFSeed.Admissible (s : AFSeed) : Prop :=
  s.Static ∧ ∃ b, s.Quiet b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
