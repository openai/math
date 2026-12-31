module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Defs

/-!
# Bent quiet caps

Compactness/geometry predicates for Zc3 and Ak1.

Use a single Cartesian chart, `p : V 4`; time `p 0` measured **outward** (thus
towards the global past on a past cap). All uses of “future direction” on such
a cap refer to *increasing* coordinate time. The chart will be sliced even
through the boundary; equations, regularity and data matching hold on open
neighborhoods (including the nonphysical side of Scri). Geometry of the
compactum K is encoded locally by inequalities. For example, instead of
supplying generator parameterizations, we will deduce continuation from the
face and corner conditions.

Caps use bent bottoms. Thus even their static part is genuinely compact,
ending at Scri; the rest of the static region can be attached separately.
`Past`, `Future` specify such caps and the **physical** Cauchy data (weak matching).
After recoloring the spacetime collar can be made to agree identically with the
static model on the outer part (alignment); we can also impose another desired
vacuum chamber germ along a compact part of the inner bottom.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cartan Filter Set
open scoped ContDiff Topology

/-! ### Shape

Not inherently tied to vacuum; also usable with conformal matter evolutions.
-/

/-- Nonzero future-null gradient: face with inward conormal `df` is outflow. -/
def Outflow (c : Cap) (f : V 4 → ℝ) (p : V 4) : Prop :=
  0 < Coord.gradUp c.g f p 0 ∧
    bil (c.g p) (Coord.gradUp c.g f p) (Coord.gradUp c.g f p) = 0

/-- Compact cap with a regular cone vertex `v`. `K` includes bottom and Scri. -/
structure PastShape (c : Cap) (K : Set (V 4)) (v : V 4) : Prop where
  compact : IsCompact K
  local_iff {p} : p ∈ K → p ≠ v →
    ∀ᶠ q in 𝓝 p, q ∈ K ↔ 0 ≤ q 0 ∧ 0 ≤ c.Ω q
  scri {p} : p ∈ K → p ≠ v → c.Ω p = 0 → Outflow c c.Ω p
  vertex : v ∈ K
  time_pos : 0 < v 0
  Ω_zero : c.Ω v = 0
  crit : fderiv ℝ c.Ω v = 0
  hess : ∃ b : ℝ, b < 0 ∧ Coord.hessian c.g c.Ω v = b • c.g v
  cone_iff : ∀ᶠ q in 𝓝 v, q ∈ K ↔ 0 ≤ c.Ω q ∧ 0 ≤ Coord.gradUp c.g c.Ω q 0

/-- Compact cap through a band of outgoing sheets.

The band is `0 ≤ h ≤ a`; larger values simply mark its open complement in
the cap. Can take `a = 0` to specify only a horizon. `h` is optical even through
an open margin there. The band meets Scri only transversely, off the bottom. -/
structure FutureShape (k : ℕ∞ω) (c : Cap) (K : Set (V 4)) (h : V 4 → ℝ) (a : ℝ) : Prop where
  compact : IsCompact K
  local_iff {p} : p ∈ K →
    ∀ᶠ q in 𝓝 p, q ∈ K ↔ 0 ≤ q 0 ∧ 0 ≤ c.Ω q ∧ 0 ≤ h q
  scri {p} : p ∈ K → c.Ω p = 0 → Outflow c c.Ω p
  nonneg : 0 ≤ a
  outside {p} : p ∈ K → a < h p → ∀ᶠ q in 𝓝 p, a < h q
  optical {p} : p ∈ K → h p ≤ a →
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k h q ∧ Outflow c h q
  transverse {p} : p ∈ K → h p ≤ a → c.Ω p = 0 →
    0 < p 0 ∧ bil (c.g p) (Coord.gradUp c.g c.Ω p) (Coord.gradUp c.g h p) < 0

/-! ### Static model -/

def edgeWeight (R y : ℝ) : ℝ :=
  let t := R * y
  R / (1 + Real.smoothTransition (4 * t - 1) * (t - 1))

def edgeΩ (m R : ℝ) (p : V 4) : ℝ :=
  let y := Far.y (Static.bend m R p)
  edgeWeight R y * y

def edgeMetric (m R : ℝ) (p : V 4) : Mat 4 4 :=
  edgeWeight R (Far.y (Static.bend m R p)) ^ 2 •
    Coord.pullback (Static.bend m R) (Static.h m) p

/-- Bent collar: conformal factor adjusted to be one near the inner part
of the static bottom. Defined also for the static continuation to earlier
slices through Scri. -/
def edge (m R : ℝ) : Cap where
  Ω := edgeΩ m R
  g := edgeMetric m R
  d p :=
    if edgeΩ m R p = 0 then (pd 0 (edgeΩ m R) p)⁻¹ • pd 0 (Coord.weyl (edgeMetric m R)) p
    else (edgeΩ m R p)⁻¹ • Coord.weyl (edgeMetric m R) p

/-! ### Weak legs -/

/-- Common bottom data; prescribe `d` through radius `R`, the static model
from there on. Sign in `d` is with normal in direction of increasing cap time. -/
structure Leg (k : ℕ∞ω) (m R : ℝ) (d : Data) (c : Cap) (K : Set (V 4)) : Prop where
  vacuum {p} : p ∈ K → ∀ᶠ q in 𝓝 p, c.Vacuum k q
  mass : 0 ≤ m
  radius : 20000 * m < R
  inner {x} : tx 0 x ∈ K → rad x ≤ R →
    ∀ᶠ y in 𝓝 x, c.Ω (tx 0 y) = 1 ∧ Coord.sliceData c.physical 0 y = d y
  outer {x} : tx 0 x ∈ K → R ≤ rad x →
    ∀ᶠ y in 𝓝 x, c.Ω (tx 0 y) = (edge m R).Ω (tx 0 y) ∧
      (c.Ω (tx 0 y) ≠ 0 →
        Coord.sliceData c.physical 0 y = Coord.sliceData (edge m R).physical 0 y)

/-- Quiet past leg. -/
structure Past (k : ℕ∞ω) (m R : ℝ) (d : Data)
    (c : Cap) (K : Set (V 4)) (v : V 4) : Prop
    extends Leg k m R d c K, PastShape c K v where
  bottom {x} : tx 0 x ∈ K ↔ rad x ≤ 10 * R

/-- Quiet future leg; `α` marks the outgoing band on the bottom slice. -/
structure Future (k : ℕ∞ω) (m R : ℝ) (d : Data) (α : V 3 → ℝ) (a : ℝ)
    (c : Cap) (K : Set (V 4)) (h : V 4 → ℝ) : Prop
    extends Leg k m R d c K, FutureShape k c K h a where
  bottom {x} : tx 0 x ∈ K ↔ rad x ≤ 10 * R ∧ 0 ≤ α x
  band {x} : 0 ≤ α x → α x ≤ a → ∀ᶠ y in 𝓝 x, h (tx 0 y) = α y
  off_band {x} : tx 0 x ∈ K → a < α x → a < h (tx 0 x)
  outer_α {x} : R ≤ rad x → a < α x

/-- Static alignment. -/
def Aligned (m R : ℝ) (c : Cap) : Prop :=
  ∀ ⦃x⦄, R ≤ rad x → rad x ≤ 10 * R → ∀ᶠ p in 𝓝 (tx 0 x),
    c.g p = (edge m R).g p ∧ c.Ω p = (edge m R).Ω p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet
