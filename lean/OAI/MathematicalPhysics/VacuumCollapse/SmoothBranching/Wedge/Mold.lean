module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Outflow wedges: definitions and construction API

Here are the regions from Hh1, [V] H1, in I spacetime.
A mold is chosen for a fixed reference. It determines various domains:

* `cap` is the large domain up to a slightly post-horizon strict barrier.
* The main domain `D` shapes this more precisely near the red ray, where
  in the aligned chart it's below the upper barrier of a sector.
* There are also dropped barriers (`dip`, `moving`), active only in a thin
  band near the red ray. In particular `moving` allows variation of the
  scale in time to preserve outflow.

No torus copies or quotient in time or space. The domains are open.
Although they can follow a varying frame, the design is fixed. We use
strict barriers of this reference design at ordinary nonred points,
and the quantitative indicial calculation only at infinitesimal distance
from the red ray.

* `Ref`: data of the reference.
* `View`: rates and a coordinate function; typically from frame slots.
* `Mold.Built`: concrete geometry requirements of the design,
  tested at the reference.
* `Mold.ConstructionAPI`: how to choose the mold, and refine (take
  a cap closer to the horizon).
* `Close`, `CloseSlots`: a perturbed frame is uniformly close through first
  derivatives.
* `Honed`: sufficient local test for outflow.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open Geometry Bichar Set Filter Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {a : ℕ}

/-! ## Data -/

/-- View used to define domains, with spatial coordinates in terms of
Eulerian. Near the red ray we'll generally use aligned coordinates
`(v,θ)` from a slot. -/
structure View where
  r : Frame.Rates
  coord : V 4 → V 3

def View.slot (r : Frame.Rates) (s : ℝ → Frame.Slot a) : View :=
  ⟨r, fun x => (s (x 0)).inv (sp x)⟩

def View.v (c : View) (x : V 4) : ℝ := c.coord x 0

def View.ρ (c : View) (x : V 4) : ℝ := c.r.rho (sp (c.coord x))

structure Ref (a : ℕ) where
  g : Met
  h : Sheet
  P : ℝ
  /-- Outer radius of reference chamber. -/
  R : ℝ
  r : Frame.Rates
  s : ℝ → Frame.Slot a

namespace Ref
variable (R : Ref a)

def view : View := View.slot R.r R.s

def chamber : Set (V 4) := shell 0 R.R

/-- Reference configuration. The `upper` field is the consequence
of horizon zoom geometry needed here: locally on the inside,
the aligned longitudinal coordinate is at most a constant times the
anisotropic radius. -/
structure OK : Prop where
  small : R.R < 0.25
  setting : R.h.Setting R.g R.P 0 R.R
  gentle : ∃ ξ, R.h.Gentle R.g (-1) ξ
  only : R.h.Only R.g (R.chamber ∩ {x | 0 ≤ R.h.gap x})
  aligned : Frame.Aligned R.P R.g R.r R.s
  match_ray (t) : R.h.defect t (normed (R.s t).ray) = 0
  high (t) : ContDiffAt ℝ (a + 3 : ℕ) R.g ((R.s t).pt t)
  upper : ∃ C > 0, ∃ δ > 0, ∀ t x u, ‖x‖ ≤ δ →
    ‖sp (R.r.dil (-u) * x)‖ ≤ 1 → R.h.gap (tx t ((R.s t).X x)) ≤ 0 →
    x 0 ≤ C * Real.exp (u * R.r.κ)

end Ref

/-! ## Mold regions -/

structure Mold where
  hi : ℝ
  lo : ℝ
  /-- Correction exponent. -/
  δ : ℝ
  /-- Coordinate patch radius. -/
  rad : ℝ
  /-- Sublevels define caps. -/
  f : V 4 → ℝ
  /-- Sector angular cutoff. -/
  R : ℝ

namespace Mold

/-- Apply a dip on all smaller scales or only in a band, respectively. -/
inductive Shape
  | tip
  | ring
  deriving DecidableEq, Inhabited

/-- `tip` window is one up to 1 and zero from 2.
`ring` window is one from 1 to 4 and zero until 0.5 and from 8. -/
def Shape.win (n : Shape) (z : ℝ) : ℝ :=
  match n with
  | .tip => Real.smoothTransition (2 - z)
  | .ring => Real.smoothTransition (2 - z / 4) - Real.smoothTransition (2 - 2 * z)

variable (M : Mold)

/-- Drop from the upper level toward a lower level, on scale `d`. -/
def drop (w l : ℝ) (n : Shape) (d z : ℝ) : ℝ :=
  if d ≤ 0 then 0 else (M.hi + w - l) * n.win (z / d)

/-- Longitudinal barrier at angular radius `z`. -/
def bar (w l : ℝ) (n : Shape) (d z : ℝ) : ℝ :=
  z * (M.hi + w - M.drop w l n d z - z ^ M.δ)

/-- Large cap with level `u`. -/
def cap (u : ℝ) : Set (V 4) := {x | M.f x < u}

/-- General dipped domain. Operate with `|u|, |w|, |l-lo| ≤ 2`. -/
def region (c : View) (u w l : ℝ) (n : Shape) (d : ℝ → ℝ) : Set (V 4) :=
  {x | x ∈ M.cap u ∧ (‖c.coord x‖ ≤ M.rad →
    c.v x < M.bar w l n (d (x 0)) (c.ρ x))}

/-- Dipped domain at constant scale `d`. -/
def dip (c : View) (u w l : ℝ) (n : Shape) (d : ℝ) : Set (V 4) :=
  M.region c u w l n (fun _ => d)

/-- Main domain. -/
def D (c : View) (u w : ℝ) : Set (V 4) :=
  M.dip c u w M.lo .tip 0

@[simp] lemma bar_zero (w l : ℝ) (n : Shape) (z : ℝ) :
    M.bar w l n 0 z = z * (M.hi + w - z ^ M.δ) := by
  simp [bar, drop]

lemma mem_D (c : View) (u w : ℝ) (x : V 4) :
    x ∈ M.D c u w ↔ x ∈ M.cap u ∧
      (‖c.coord x‖ ≤ M.rad → c.v x < c.ρ x * (M.hi + w - c.ρ x ^ M.δ)) := by
  simp [D, dip, region]

@[simp] lemma dip_zero (c : View) (u w l : ℝ) (n : Shape) :
    M.dip c u w l n 0 = M.D c u w := by
  ext
  simp [mem_D, dip, region]

/-- Scale threshold for operating moving dips. -/
def d₀ : ℝ := M.R / 20

def clip (d : ℝ) : ℝ :=
  d + Real.smoothTransition (d / M.d₀ - 1) * (2 * M.d₀ - d)

/-- Scale function used for outflow, clipped outside operating range. -/
def scale (c : View) (p t : ℝ) : ℝ :=
  M.clip (p * Real.exp (c.r.κ * t))

/-- Dipped domain with moving scale for `p ≥ 0`. -/
def moving (c : View) (u w l : ℝ) (n : Shape) (p : ℝ) : Set (V 4) :=
  M.region c u w l n (M.scale c p)

/-! ## Core and patch -/

def Z : ℝ := M.hi - M.lo + 10

/-- Default sector for a given view and upper level. -/
def core (c : View) (w : ℝ) : Sector where
  r := c.r
  R := M.R
  bot := -(M.R * M.Z)
  lo := M.lo
  hi := M.hi + w
  δ := M.δ
  time := univ

def box (c : View) : Set (V 3) :=
  {x | |x 0| ≤ M.R * M.Z ∧ c.r.rho (sp x) ≤ M.R}

/-! ## Construction -/

/-- Family of possible barrier conormals. Here `b` is the upper level
minus instantaneous drop; `τ` is the derivative of the drop with respect
to log radius. For a moving barrier at scale `d`, when `d'=κd`, this
gives the full spacetime conormal. -/
def normal (c : View) (b τ : ℝ) (x : V 4) : V 4 :=
  grad c.v x - (b - (1 + M.δ) * c.ρ x ^ M.δ - τ) • grad c.ρ x -
    tx (τ * c.r.κ * c.ρ x) 0

def maxShear : ℝ :=
  M.Z * (1 + ⨆ n : Shape, ⨆ z : ℝ, |z * deriv n.win z|)

/-- A mold suited to a reference. The strict tests encode the margins
for later use, including for perturbed wedges. -/
structure Built (R : Ref a) : Prop where
  ok : R.OK
  lo : M.lo < -5
  hi : 5 < M.hi
  δ : M.δ = 0.1 * Frame.common a
  rad_pos : 0 < M.rad
  core_valid : (M.core R.view 2).Valid
  smooth : ContDiff ℝ ∞ M.f
  periodic : Function.Periodic M.f (tx R.P 0)
  inside (x) : M.f x ≤ 2 → SmoothBranching.rad (sp x) < R.R
  margin : ∃ ε > 0, ∀ x, R.h.gap x ≤ ε → M.f x < -2
  cap_radial (x) : |M.f x| ≤ 2 → 0 < sp (grad M.f x) ⬝ᵥ sp x
  cap_temporal (x) : |M.f x| ≤ 2 → (Cone.ofSlice (R.g x)).temporal (grad M.f x)
  covers (x) : R.h.gap x ≤ 0 → R.view.coord x ≠ 0 → x ∈ M.D R.view (-2) (-2)
  edge (x) : ‖R.view.coord x‖ = M.rad → M.f x ≤ 2 →
    R.view.v x < R.view.ρ x * (M.hi - 2 - R.view.ρ x ^ M.δ)
  radial {x} (hx : ‖R.view.coord x‖ ≤ M.rad)
      {b} (hb : b ∈ Icc (M.lo - 2) (M.hi + 2)) {τ} (ht : |τ| ≤ M.maxShear) :
    0 < sp (M.normal R.view b τ x) ⬝ᵥ sp x
  patch_small {x} (hx : ‖R.view.coord x‖ ≤ M.rad) :
    SmoothBranching.rad (sp x) < R.R ∧ R.view.ρ x < 1
  temporal {x} (hx : ‖R.view.coord x‖ ≤ M.rad) (hn : R.view.coord x ≠ 0)
      {b} (hb : b ∈ Icc (M.lo - 2) (M.hi + 2)) {τ} (ht : |τ| ≤ M.maxShear)
      (hv : R.view.v x = R.view.ρ x * (b - R.view.ρ x ^ M.δ)) :
    (Cone.ofSlice (R.g x)).temporal (M.normal R.view b τ x)
  box_fits (x) : R.view.coord x ∈ M.box R.view →
    ‖R.view.coord x‖ < M.rad ∧ M.f x < -2

/-- A small cap, and its difference from the main domain also lies in
a tiny coordinate patch. -/
structure Tight (R : Ref a) (ε : ℝ) : Prop where
  thin {x} (hx : M.f x ≤ 2) : R.h.gap x < ε
  narrow {x} (hx : M.f x ≤ 2) (hc : ε ≤ ‖R.view.coord x‖) (hp : ‖R.view.coord x‖ ≤ M.rad) :
    R.view.v x < R.view.ρ x * (M.hi - 2 - R.view.ρ x ^ M.δ)

/-- Same red barriers, strictly tighter cap. -/
structure Refines (N : Mold) : Prop where
  hi : M.hi = N.hi
  lo : M.lo = N.lo
  δ : M.δ = N.δ
  rad : M.rad = N.rad
  R : M.R < N.R
  thin {x} (h : M.f x ≤ 2) : N.f x < -2

class ConstructionAPI : Prop where
  exists_built {a : ℕ} {R : Ref a} : R.OK → ∀ᶠ hi in atTop, ∀ lo < -5, ∀ ε > 0,
    ∃ M : Mold, M.Built R ∧ M.hi = hi ∧ M.lo = lo ∧ M.rad < ε ∧ M.R < ε ∧ M.Tight R ε
  exists_refinement {a : ℕ} {R : Ref a} {M : Mold} :
    M.Built R → ∀ ε > 0, ∃ N : Mold, N.Built R ∧ N.Refines M ∧ N.R < ε ∧ N.Tight R ε
  shrink {a : ℕ} {R : Ref a} {M : Mold} :
    M.Built R → ∀ s ∈ Ioc 0 M.R, ({M with R := s} : Mold).Built R

export ConstructionAPI (exists_built exists_refinement shrink)

end Mold

/-! ## Variations -/

section
variable (R : Ref a)

/-- View uniformly close to the reference on the chamber. -/
structure Close (c : Hy View) : Prop where
  rates : ‖c.r - R.r‖ ≺ 1
  diff (x : Hy (V 4)) : Ev (x ∈ R.chamber) → Ev (DifferentiableAt ℝ c.coord x)
  value (x : Hy (V 4)) : Ev (x ∈ R.chamber) → ‖c.coord x - R.view.coord x‖ ≺ 1
  derivative (x : Hy (V 4)) : Ev (x ∈ R.chamber) →
    ‖fderiv ℝ c.coord x - fderiv ℝ R.view.coord x‖ ≺ 1

structure CloseSlots (r : Hy Frame.Rates) (s : Hy (ℝ → Frame.Slot a)) : Prop where
  rates : ‖r - R.r‖ ≺ 1
  diff : Ev (Differentiable ℝ s)
  value (t : Hy ℝ) : ‖s t - R.s t‖ ≺ 1
  derivative (t : Hy ℝ) : ‖deriv s t - deriv R.s t‖ ≺ 1

/-- Zeroth order test at a single point. -/
structure Approx (g : Hy Met) (x : Hy (V 4)) : Prop where
  close : ‖g x - R.g x‖ ≺ 1
  symm : Ev (g x).IsSymm

/-- Test for outflow at a point. Infinitesimally near the red ray:
use actual slot coordinates, aligned at that time for a regular
auxiliary metric. Its *value* need only match to second order in `ρ`
at this point. In particular both value tests can use the metric
on just the boundary. -/
structure Honed (c : Hy View) (g : Hy Met) (x : Hy (V 4)) : Prop extends Approx R g x where
  aligned : ‖c.coord x‖ ≺ 1 →
    ∃ s : Hy (ℝ → Frame.Slot a), ∃ aux : Hy Met,
      CloseSlots R c.r s ∧
      Ev (c.coord =ᶠ[𝓝 x] (View.slot c.r s).coord) ∧
      Ev (deriv s (x 0) = Frame.field aux c.r (x 0) (s (x 0))) ∧
      (‖g x - aux x‖ ≲ c.ρ x ^ 2) ∧
      (∀ y : Hy (V 4), ‖y - x‖ ≺ 1 →
        JetAt .base (a + 3) 1 aux y ∧ Ev (aux y).IsSymm)

end

/-! ## Geometry API -/

/-- A uniform spacetime cone in a small region (small in space).
Positive `ε` gives the cone toward the center also entirely within
a single slice, so sliced and spacetime closures agree. -/
structure Roomy (ε : ℝ) (U : Set (V 4)) : Prop where
  isOpen : IsOpen U
  small {x} (hx : x ∈ closure U) : SmoothBranching.rad (sp x) ≤ 0.25
  cone {x} (hx : x ∈ closure U) {v} (hv : ‖v + tx 0 (sp x)‖ ≤ ε)
    {t} (ht : t ∈ Ioc 0 ε) : x + t • v ∈ U

lemma Roomy.mono {ε' ε : ℝ} {U : Set (V 4)} (h : Roomy ε U)
    (he : ε' ≤ ε) : Roomy ε' U :=
  ⟨h.isOpen, fun {_} hx => h.small hx,
    fun {_} hx {_} hv {_} ht => h.cone hx (hv.trans he) ⟨ht.1, ht.2.trans he⟩⟩

namespace Mold
variable (M : Mold)

/-- Region closure certificate. -/
structure Boundary (c : View) (u w l : ℝ) (n : Shape) (d : ℝ → ℝ)
    (U : Set (V 4)) (ε : ℝ) : Prop extends Roomy ε U where
  closed (x) : x ∈ closure U ↔ M.f x ≤ u ∧
    (‖c.coord x‖ ≤ M.rad → c.v x ≤ M.bar w l n (d (x 0)) (c.ρ x))
  interior_closure : interior (closure U) = U

/-- Basic geometry certificate for a view. Given a built mold, this
holds for all close views, with the same positive `ε`. -/
structure Fit (R : Ref a) (c : View) (ε : ℝ) : Prop where
  pos : 0 < ε
  built : M.Built R
  valid {w} (hw : |w| ≤ 2) : (M.core c w).Valid
  roomy_cap {u} (hu : |u| ≤ 2) : Roomy ε (M.cap u)
  closed_cap {u} (hu : |u| ≤ 2) (x) : x ∈ closure (M.cap u) ↔ M.f x ≤ u
  dip {u w l n d} (hu : |u| ≤ 2) (hw : |w| ≤ 2) (hl : |l - M.lo| ≤ 2)
      (hd : d ∈ Icc 0 (2 * M.d₀)) :
    M.Boundary c u w l n (fun _ => d) (M.dip c u w l n d) ε
  moving {u w l n p} (hu : |u| ≤ 2) (hw : |w| ≤ 2)
      (hl : |l - M.lo| ≤ 2) (hp : 0 ≤ p) :
    M.Boundary c u w l n (M.scale c p) (M.moving c u w l n p) ε
  roomy_D {u w} (hu : |u| ≤ 2) (hw : |w| ≤ 2) : Roomy ε (M.D c u w)
  closed_D {u w} (hu : |u| ≤ 2) (hw : |w| ≤ 2) (x) :
    x ∈ closure (M.D c u w) ↔ M.f x ≤ u ∧
      (‖c.coord x‖ ≤ M.rad → c.v x ≤ c.ρ x * (M.hi + w - c.ρ x ^ M.δ))
  nested {u w u' w' x} (hu : |u| ≤ 2) (hw : |w| ≤ 2)
      (hu' : u < u') (hw' : w < w') (hx : x ∈ closure (M.D c u w))
      (hn : c.coord x ≠ 0) : x ∈ M.D c u' w'
  patch {x} (hx : x ∈ R.chamber) (hc : ‖c.coord x‖ ≤ M.rad) : c.ρ x < 1
  box_fits {x} (hx : x ∈ R.chamber) (hc : c.coord x ∈ M.box c) :
    ‖c.coord x‖ < M.rad ∧ M.f x < -2
  box_of_sector {w} (hw : |w| ≤ 2) : (M.core c w).space ⊆ M.box c
  mem_of_sector {u w} (hu : |u| ≤ 2) (hw : |w| ≤ 2)
      {x} (hx : x ∈ R.chamber) (hc : c.coord x ∈ (M.core c w).space) :
    x ∈ M.D c u w
  sector_of_mem {u w} (hu : |u| ≤ 2) (hw : |w| ≤ 2)
      {x} (hx : x ∈ M.D c u w) (hc : ‖c.coord x‖ ≤ ε) :
    c.coord x ∈ (M.core c w).space

/-- Slot coordinates map not just a tiny neighborhood but the whole
sector into the wedge. -/
structure Maps (R : Ref a) (r : Frame.Rates) (s : ℝ → Frame.Slot a) : Prop where
  ok (t) : (s t).OK
  map_box {z} (hz : sp z ∈ M.box (View.slot r s)) : Frame.chart s z ∈ R.chamber
  map {u w} (hu : |u| ≤ 2) (hw : |w| ≤ 2) :
    MapsTo (Frame.chart s) (M.core (View.slot r s) w).domain (M.D (View.slot r s) u w)

end Mold

/-- Wedge geometry including outflow. -/
class MoldAPI : Prop where
  close_slots {a : ℕ} {R : Ref a} : R.OK → CloseSlots R R.r R.s
  close {a : ℕ} {R : Ref a} : R.OK → Close R R.view
  close_slot {a : ℕ} {R : Ref a} (h : R.OK)
      {r : Hy Frame.Rates} {s : Hy (ℝ → Frame.Slot a)} :
    CloseSlots R r s → Close R (View.slot r s)

  fits {a : ℕ} {R : Ref a} {M : Mold} (b : M.Built R) :
    ∃ ε > 0, ∀ c : Hy View, Close R c → Ev (M.Fit R c ε)
  fit {a : ℕ} {R : Ref a} {M : Mold} (b : M.Built R) :
    ∃ ε > 0, M.Fit R R.view ε
  maps {a : ℕ} {R : Ref a} {M : Mold} (b : M.Built R)
      {r : Hy Frame.Rates} {s : Hy (ℝ → Frame.Slot a)} :
    CloseSlots R r s → Ev (M.Maps R r s)

  wValid {a : ℕ} {R : Ref a} {M : Mold} (b : M.Built R) {c : Hy View}
      (hc : Close R c) {w : Hy ℝ} (hw : Ev (|w| ≤ 2)) :
    WValid (M.core c w)

  tight {a : ℕ} {R : Ref a} {M : Mold} (b : M.Built R)
      {ε : ℝ} (ht : M.Tight R ε) {c : Hy View} (hc : Close R c) :
    Ev (∀ x, M.f x ≤ 2 → ε ≤ ‖c.coord x‖ → ‖c.coord x‖ ≤ M.rad →
      c.v x < c.ρ x * (M.hi - 2 - c.ρ x ^ M.δ))

  persists {a : ℕ} {R : Ref a} {M : Mold} (b : M.Built R)
      {u w : ℝ} (hu : |u| ≤ 2) (hw : |w| ≤ 2) {c : Hy View} (hc : Close R c)
      {x : V 4} {k : Hy ℤ} {y : Hy (V 4)}
      (he : ‖y - (x + tx (k * R.P) 0)‖ ≺ 1) :
    (x ∈ M.D R.view u w → Ev (y ∈ M.D c u w)) ∧
    (Ev (y ∈ closure (M.D c u w)) → x ∈ closure (M.D R.view u w))

  temporal_approx {a : ℕ} {R : Ref a} {M : Mold} (b : M.Built R)
      {g : Hy Met} {x : Hy (V 4)} (hg : Approx R g x) (hx : Ev (|M.f x| ≤ 2)) :
    Ev ((Cone.ofSlice (g x)).temporal (grad M.f x))

  step_cap {a : ℕ} {R : Ref a} {M : Mold} (b : M.Built R)
      {u : Hy ℝ} (hu : Ev (|u| ≤ 2))
      {g : Hy Met} {x : Hy (V 4)} (hx : Ev (x ∈ closure (M.cap u)))
      (hg : Ev (x ∈ frontier (M.cap u)) → Approx R g x) :
    Ev (PDE.PastStep g (closure (M.cap u)) x)

  step_D {a : ℕ} {R : Ref a} {M : Mold} (b : M.Built R)
      {c : Hy View} (hc : Close R c) {u w : Hy ℝ}
      (hu : Ev (|u| ≤ 2)) (hw : Ev (|w| ≤ 2))
      {g : Hy Met} {x : Hy (V 4)} (hx : Ev (x ∈ closure (M.D c u w)))
      (hg : Ev (x ∈ frontier (M.D c u w)) → Honed R c g x) :
    Ev (PDE.PastStep g (closure (M.D c u w)) x)

  step_moving {a : ℕ} {R : Ref a} {M : Mold} (b : M.Built R)
      {c : Hy View} (hc : Close R c) {u w l p : Hy ℝ} {n : Hy Mold.Shape}
      (hu : Ev (|u| ≤ 2)) (hw : Ev (|w| ≤ 2))
      (hl : Ev (|l - M.lo| ≤ 2)) (hp : Ev (0 ≤ p))
      {g : Hy Met} {x : Hy (V 4)} (hd : Ev (p * Real.exp (c.r.κ * x 0) ≤ M.d₀))
      (hx : Ev (x ∈ closure (M.moving c u w l n p)))
      (hg : Ev (x ∈ frontier (M.moving c u w l n p)) → Honed R c g x) :
    Ev (PDE.PastStep g (closure (M.moving c u w l n p)) x)

  /-- Reference main domain is a past set in the spacetime. -/
  past_D {a : ℕ} {R : Ref a} {M : Mold} (b : M.Built R)
      {u w : ℝ} (hu : |u| ≤ 2) (hw : |w| ≤ 2) :
    (Lor.ofSlice R.g).PastSet univ (M.D R.view u w)

  /-- Uniform exterior lifetime; only the shell hypotheses of the
  reference are needed. -/
  lifetime {a : ℕ} {R : Ref a} (h : R.OK)
      {δ : ℝ} (hd : 0 < δ)
      {g : Hy Met} {U : Hy (Set (V 4))}
      (hU : Ev (U ⊆ R.chamber))
      (hg : ∀ x : Hy (V 4), Ev (x ∈ U) → Approx R g x) :
    ∃ T : ℝ, ∃ η > 0, Ev (∀ x y : V 4, δ ≤ R.h.gap x →
      (Lor.ofSlice g).Causal U x y → η ≤ R.h.gap y ∧ y 0 - x 0 ≤ T)

namespace Ref.OK
export MoldAPI (close_slots close close_slot lifetime)
end Ref.OK

namespace Mold.Built
export MoldAPI (fits fit maps wValid tight persists temporal_approx step_cap step_D step_moving past_D)
end Mold.Built

/-! ## Using the windows -/

namespace Mold

variable {M : Mold}

namespace Shape

lemma win_nonneg (n : Shape) {z : ℝ} (h : 0 ≤ z) : 0 ≤ n.win z := by
  cases n with
  | tip => exact Real.smoothTransition.nonneg _
  | ring =>
    exact sub_nonneg.mpr <| Real.smoothTransition.monotone (by linarith)

lemma win_le_one (n : Shape) (z : ℝ) : n.win z ≤ 1 := by
  cases n with
  | tip => exact Real.smoothTransition.le_one _
  | ring =>
    exact (sub_le_self _ <| Real.smoothTransition.nonneg _).trans
      (Real.smoothTransition.le_one _)

lemma tip_win_one {z : ℝ} (h : z ≤ 1) : tip.win z = 1 := by
  simp only [win]
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma tip_win_zero {z : ℝ} (h : 2 ≤ z) : tip.win z = 0 := by
  simp only [win]
  exact Real.smoothTransition.zero_iff_nonpos.mpr (by linarith)

lemma tip_antitone : Antitone tip.win :=
  fun _ _ h => Real.smoothTransition.monotone (sub_le_sub_left h _)

lemma ring_win_one {z : ℝ} (h : 1 ≤ z) (h' : z ≤ 4) : ring.win z = 1 := by
  simp only [win]
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_iff_nonpos.mpr (by linarith), sub_zero]

lemma ring_win_zero {z : ℝ} (h : z ≤ 0.5) : ring.win z = 0 := by
  simp only [win]
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), sub_self]

lemma win_zero (n : Shape) {z : ℝ} (h : 8 ≤ z) : n.win z = 0 := by
  cases n with
  | tip => exact tip_win_zero (by linarith)
  | ring =>
    simp only [win]
    rw [Real.smoothTransition.zero_iff_nonpos.mpr (by linarith),
      Real.smoothTransition.zero_iff_nonpos.mpr (by linarith), sub_self]

lemma win_smooth (n : Shape) : ContDiff ℝ ∞ n.win := by
  cases n <;> unfold Shape.win
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
      (Real.smoothTransition.contDiff.comp (by fun_prop))

end Shape

variable {w l : ℝ}

lemma Built.level_le {R : Ref a} (b : M.Built R) (hw : |w| ≤ 2)
    (hl : |l - M.lo| ≤ 2) : l ≤ M.hi + w := by
  linarith [b.hi, b.lo, (abs_le.mp hw).1, (abs_le.mp hl).2]

lemma drop_mem (h : l ≤ M.hi + w) (n : Shape) (d : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    M.drop w l n d z ∈ Icc 0 (M.hi + w - l) := by
  have g := sub_nonneg.mpr h
  by_cases h' : d ≤ 0
  · rw [drop, ite_eq_left h']
    exact ⟨le_rfl, g⟩
  · rw [drop, ite_eq_right h']
    exact ⟨mul_nonneg g (n.win_nonneg <| div_nonneg hz (not_le.mp h').le),
      mul_le_of_le_one_right g (n.win_le_one _)⟩

lemma bar_le (h : l ≤ M.hi + w) (n : Shape) (d : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    M.bar w l n d z ≤ z * (M.hi + w - z ^ M.δ) :=
  mul_le_mul_of_nonneg_left
    (sub_le_sub (sub_le_self _ (drop_mem h n d hz).1) le_rfl) hz

lemma le_bar (h : l ≤ M.hi + w) (n : Shape) (d : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    z * (l - z ^ M.δ) ≤ M.bar w l n d z :=
  mul_le_mul_of_nonneg_left
    (sub_le_sub (le_sub_comm.mpr (drop_mem h n d hz).2) le_rfl) hz

lemma bar_tip_anti (h : l ≤ M.hi + w) {d d' : ℝ} (hd : d ≤ d')
    {z : ℝ} (hz : 0 ≤ z) : M.bar w l .tip d' z ≤ M.bar w l .tip d z := by
  suffices M.drop w l .tip d z ≤ M.drop w l .tip d' z from
    mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub le_rfl this) le_rfl) hz
  rcases le_or_gt d 0 with h'|h'
  · rw [drop, ite_eq_left h']
    exact (drop_mem h .tip d' hz).1
  · rw [drop, ite_eq_right h'.not_ge, drop, ite_eq_right (h'.trans_le hd).not_ge]
    exact mul_le_mul_of_nonneg_left
      (Shape.tip_antitone <| div_le_div_of_nonneg_left hz h' hd)
      (sub_nonneg.mpr h)

section
variable (M w l) {d z : ℝ}

lemma bar_tip (hd : 0 < d) (h : z ≤ d) :
    M.bar w l .tip d z = z * (l - z ^ M.δ) := by
  rw [bar, drop, ite_eq_right hd.not_ge, Shape.tip_win_one ((div_le_one hd).mpr h),
    mul_one, sub_sub_cancel]

lemma bar_ring (hd : 0 < d) (h : d ≤ z) (h' : z ≤ 4 * d) :
    M.bar w l .ring d z = z * (l - z ^ M.δ) := by
  rw [bar, drop, ite_eq_right hd.not_ge,
    Shape.ring_win_one ((one_le_div hd).mpr h) ((div_le_iff₀ hd).mpr h'),
    mul_one, sub_sub_cancel]

lemma bar_ring_small (h : z ≤ 0.5 * d) :
    M.bar w l .ring d z = z * (M.hi + w - z ^ M.δ) := by
  rw [bar, drop]
  split_ifs with hd
  · rw [sub_zero]
  · rw [Shape.ring_win_zero ((div_le_iff₀ (not_le.mp hd)).mpr h), mul_zero, sub_zero]

lemma bar_large (n : Shape) (h : 8 * d ≤ z) :
    M.bar w l n d z = z * (M.hi + w - z ^ M.δ) := by
  rw [bar, drop]
  split_ifs with hd
  · rw [sub_zero]
  · rw [n.win_zero ((le_div_iff₀ (not_le.mp hd)).mpr h), mul_zero, sub_zero]

end

/-! ## Moving levels -/

lemma Built.pos {R : Ref a} (b : M.Built R) : 0 < M.d₀ :=
  div_pos b.core_valid.R.1 (by norm_num)

lemma clip_eq_small (h : 0 < M.d₀) {d : ℝ} (hd : d ≤ M.d₀) : M.clip d = d := by
  rw [clip, Real.smoothTransition.zero_iff_nonpos.mpr
    (sub_nonpos.mpr ((div_le_one h).mpr hd)), zero_mul, add_zero]

lemma clip_eq_large (h : 0 < M.d₀) {d : ℝ} (hd : 2 * M.d₀ ≤ d) :
    M.clip d = 2 * M.d₀ := by
  rw [clip, Real.smoothTransition.one_of_one_le
    (by linarith [(le_div_iff₀ h).mpr hd]), one_mul, add_sub_cancel]

lemma clip_mem (h : 0 < M.d₀) (d : ℝ) :
    M.clip d ∈ Icc (min d (2 * M.d₀)) (2 * M.d₀) := by
  rcases le_total (2 * M.d₀) d with hd | hd
  · rw [clip_eq_large h hd]
    exact ⟨min_le_right .., le_rfl⟩
  rw [min_eq_left hd, clip]
  have g := sub_nonneg.mpr hd
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) g)
  · exact (le_sub_iff_add_le').mp (mul_le_of_le_one_left g (Real.smoothTransition.le_one _))

@[simp] lemma scale_zero (M : Mold) (c : View) (t : ℝ) : M.scale c 0 t = 0 := by
  rw [scale, zero_mul, clip, zero_div, Real.smoothTransition.zero_iff_nonpos.mpr
    (by norm_num), zero_mul, add_zero]

lemma Built.scale_eq {R : Ref a} (b : M.Built R) {c : View} {p t : ℝ}
    (hd : p * Real.exp (c.r.κ * t) ≤ M.d₀) :
    M.scale c p t = p * Real.exp (c.r.κ * t) :=
  clip_eq_small b.pos hd

lemma Built.scale_mem {R : Ref a} (b : M.Built R) (c : View) {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    M.scale c p t ∈ Icc 0 (2 * M.d₀) :=
  let h := clip_mem b.pos (p * Real.exp (c.r.κ * t))
  ⟨le_trans (le_min (by positivity) (by linarith [b.pos])) h.1, h.2⟩

@[simp] lemma moving_zero (M : Mold) (c : View) (u w l : ℝ) (n : Shape) :
    M.moving c u w l n 0 = M.D c u w := by
  rw [moving, show M.scale c 0 = fun _ => 0 from funext (scale_zero _ _)]
  exact dip_zero ..

/-! ## Refinements -/

lemma Refines.D_eq {N : Mold} (h : M.Refines N)
    (c : View) {u u' : ℝ} (hu : u ≤ 2) (hu' : -2 ≤ u') (w : ℝ) :
    M.D c u w = N.D c u' w ∩ M.cap u := by
  ext x
  rw [mem_inter_iff, mem_D, mem_D, h.rad, h.hi, h.δ]
  constructor
  · rintro ⟨hx, hv⟩
    exact ⟨⟨lt_of_lt_of_le (h.thin ((le_of_lt hx).trans hu)) hu', hv⟩, hx⟩
  · exact fun h => ⟨h.2, h.1.2⟩

end Mold

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge
