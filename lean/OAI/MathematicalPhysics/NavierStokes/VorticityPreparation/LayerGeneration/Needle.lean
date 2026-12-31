module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Exhibit
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Models
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.StationProof
public import OAI.Analysis.VectorCalculus.MatrixIdentities
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.ExponentialBounds


open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration

open Set Metric VortexLayer LocalizedVorticity LocalizedVorticity.Lens VortexWinding
open scoped FastVector

/-! ## Common deployment budget of ascent -/

/-- Exterior parameters are carried by the booth. No condition on the
smallness of its accuracy parameter ε here: geometry runs on *reference*
motions, not on the actual deployed pulses. -/
structure Aperture (p : TierBudgets) (b : Booth) : Prop extends b.Good where
  length : 100 * b.W ≤ b.L
  harmonic : b.r = p.tierBudget 79000
  support : b.W = p.tierBudget 81000
  radial : b.H = p.tierBudget 85000
  cost : b.P = p.tierBudget 100000
  deploy {F : Motion} {a c : ℝ} :
    F.IsMove → F.SupportedIn (closedBall 0 (p.tierBudget 60000)) →
    F.Bound (p.tierBudget 70000) →
    (p.tierBudget 99000)⁻¹ ≤ c - a →
    ∃ G : Motion, (b.budget (p.tierBudget 60000)).Event a c G ∧ G c = F 1 ∧
      ∀ t, (G.freeze t).Bound (p.tierBudget 98000)

/-! ## Diagonal scales -/

namespace Resonance

def diag (a b c : ℝ) : Mat 3 3 := matDiag ![a, b, c]

theorem diag_apply (a b c : ℝ) (x : R3) :
    diag a b c x = !₂[a * x 0, b * x 1, c * x 2] :=
  matDiag_three ..

end Resonance

open Resonance (diag)

theorem diag_0 (a b c : ℝ) (x : R3) : diag a b c x 0 = a * x 0 := matDiag_apply _ _ 0
theorem diag_1 (a b c : ℝ) (x : R3) : diag a b c x 1 = b * x 1 := matDiag_apply _ _ 1
theorem diag_2 (a b c : ℝ) (x : R3) : diag a b c x 2 = c * x 2 := matDiag_apply _ _ 2

theorem norm_diag (a b c : ℝ) :
    ‖diag a b c‖ ≤ max (max |a| |b|) |c| := by
  apply norm_matDiag_le
  intro i; fin_cases i <;> simp

theorem diag_det (a b c : ℝ) : (diag a b c).det = a * b * c := by
  simp [Resonance.diag, det_matDiag, Fin.prod_univ_three]

def zoom (a b : ℝ) : Mat 3 3 := diag a a b

theorem zoom_apply (a b : ℝ) (x : R3) :
    zoom a b x = put (a • hor x) (b * x 2) :=
  Resonance.diag_apply ..

@[simp] theorem hor_zoom (a b : ℝ) (x : R3) :
    hor (zoom a b x) = a • hor x := by rw [zoom_apply, hor_put]

@[simp] theorem third_zoom (a b : ℝ) (x : R3) :
    zoom a b x 2 = b * x 2 := diag_2 ..

theorem zoom_0 (a b : ℝ) (x : R3) : zoom a b x 0 = a * x 0 := diag_0 ..
theorem zoom_1 (a b : ℝ) (x : R3) : zoom a b x 1 = a * x 1 := diag_1 ..

theorem zoom_zoom (a b c d : ℝ) (x : R3) :
    zoom a b (zoom c d x) = zoom (a * c) (b * d) x := by
  ext i; fin_cases i <;> simp [zoom_0, zoom_1, mul_assoc]

theorem zoom_one (x : R3) : zoom 1 1 x = x := by
  ext i; fin_cases i <;> simp [zoom_0, zoom_1]

theorem norm_zoom (a b : ℝ) : ‖zoom a b‖ ≤ max |a| |b| := by
  simpa [zoom] using norm_diag a a b

theorem zoom_det (a b : ℝ) : (zoom a b).det = a * a * b := diag_det ..

theorem vertScale_zoom (b : ℝ) : vertScale b = zoom 1 b := by
  apply ContinuousLinearMap.ext
  intro x; rw [vertScale_apply, zoom_apply, one_smul]

namespace Layout

/-- Physical-scale axes in label space, for contraction depth `r`:
(r, r, r⁻²). Picture the two horizontal coordinate tangents of
the placement as having physical length 1/r per label unit. -/
abbrev axis (r : ℝ) := zoom r (r ^ 2)⁻¹

theorem ax_eq (c : Chart) (t : ℝ) : c.ax t = axis (c.R t) := by
  rw [Chart.ax, vertScale_zoom]
  apply ContinuousLinearMap.ext
  intro x; ext i
  fin_cases i <;> simp [axis, zoom_0, zoom_1]
  by_cases h : c.R t = 0
  · simp [h]
  field_simp

end Layout

/-! ## Flat labels

In a circular model of (positive) physical size $d$, the Jacobian from model
coordinates (second coordinate > $-π$) is $d^3$. Take volume labels with two equally scaled
horizontal axes and longitude period $r^{-2}$ (parameter $r$: native depth). Even
when we wind this body further we keep the labels. Label functions such
as the mask `hot` don't need to know where we're placing it.
-/

/-- A body in flat labels. -/
structure Flat where
  /-- Model size. -/
  d : ℝ
  /-- Depth. -/
  r : ℝ
  /-- Temperature in model coordinates: positive defines the aperture. -/
  warm : R3 → ℝ

namespace Flat
variable (c : Flat)

/-- Longitude period in flat labels. -/
def per := (c.r ^ 2)⁻¹

/-- Flat width scale. -/
def w := c.r * (c.d ^ (1.5 : ℝ))

def label : Mat 3 3 := zoom c.w c.per

def model : Mat 3 3 := zoom c.w⁻¹ (c.r ^ 2)

def D := {x | 0 < c.warm x}

def dom : Set R3 := {x | c.model x ∈ c.D}

/-- Round off only the very edge of the mask to make its support
pushable (interior, compact modulo period). -/
def quench (t : ℝ) := t * Real.smoothTransition (100 * t - 1)

theorem quench_zero {t : ℝ} (ht : t ≤ 0.01) : quench t = 0 := by
  rw [quench, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem quench_eq {t : ℝ} (ht : 0.02 ≤ t) : quench t = t := by
  rw [quench, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem quench_one : quench 1 = 1 := quench_eq (by norm_num)

theorem quench_bounds {t : ℝ} (ht : 0 ≤ t) : quench t ∈ Icc 0 t :=
  ⟨mul_nonneg ht (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right ht (Real.smoothTransition.le_one _)⟩

def hot (x : R3) := quench (c.warm (c.model x))

def core : Set R3 := {x | 0.99 ≤ c.hot x}

theorem mem_core (x : R3) : x ∈ c.core ↔ 0.99 ≤ c.warm (c.model x) := by
  change 0.99 ≤ quench _ ↔ _
  generalize c.warm _ = t
  constructor
  · intro h
    rcases le_total 0 t with ht | ht
    · exact h.trans (quench_bounds ht).2
    · rw [quench_zero (by linarith)] at h; norm_num at h
  · intro h; rwa [quench_eq (by linarith)]

/-- Room labels (when used on a Twin). -/
def room (b : Bool) : Set R3 :=
  {x | c.model x - Twin.location b ∈ ctube 1 1}

/-- Placement at native depth. -/
def place (x : R3) := c.d • volumeCoordinates (c.model x)

/-- Chart on this body. -/
def chart (R : ℝ → ℝ) (F : ℝ → R3 → R3) : Chart :=
  ⟨c.dom, c.per, R, F⟩

end Flat

/-! ## Needle

One stack of Twin steps. At index $0$ (split), a body $T$ of size $d_0$
at depth $R_0$: both free within geometry factors. At two higher levels,
depths matching (again flexibly) those requested for the beginning and
end of comparison. Think of starting with $T$ at split, pre-winding to
index `is`, then replaying the designated motion which unwinds it to
index `fin`. Only the replay happens during the comparison.

Coordinate permutation: stack and replay run in the cyclical permutation
of axes relative to the native circular placement.
-/

/-- Geometric input: stack data and specific deep replay. See `Needle.OK`. -/
structure Needle where
  p : TierBudgets
  booth : Booth
  t : Twin
  w : Ward
  R0 : ℝ
  d0 : ℝ
  /-- Index at $t_s$. -/
  is : ℕ
  /-- Index at $t_f$. -/
  fin : ℕ
  s : ℝ
  f : ℝ
  R : ℝ → ℝ
  M : Motion

namespace Needle
variable (n : Needle)

abbrev L := n.booth.L

abbrev budget := n.booth.budget (n.p.tierBudget 60000)

abbrev Event := n.budget.Event

def depth (i : ℕ) := n.R0 * (n.t.d : ℝ) ^ i

def size (i : ℕ) := n.d0 * (n.t.L : ℝ) ^ i

/-- The split body. -/
def T : Flat := ⟨n.d0, n.R0, n.w.warm⟩

/-- The larger body. -/
def U : Flat := ⟨n.size n.is, n.depth n.is, n.w.warm⟩

/-- Stack of zero-angle steps at the split scale. Used as a pose by taking time 1. -/
def stack (i : ℕ) : Motion := (n.t.stack i).dilate n.d0

def replay (t : ℝ) (x : R3) :=
  n.M t (n.stack n.is 1 (cyc3 (n.T.place x)))

/-- Geometric inputs. -/
structure GeoOK : Prop where
  twin : ∃ k, n.t.Law k
  ward : ∃ P ≤ n.p.keel, n.w.Law n.t P
  deg : (n.t.d : ℝ) ≤ n.p.keel
  slack (i : ℕ) : (n.t.d : ℝ) ^ i ≤ n.p.V ^ 10 →
    (n.t.L : ℝ) ^ i ≤ n.p.keel ∧ n.t.K ^ i ≤ n.p.keel
  split : Within n.p.keel n.R0 (n.p.κ ^ (0.5 : ℝ))
  place : Within n.p.keel n.d0 1
  begin_depth : Within n.p.keel (n.depth n.is) n.p.Rs
  end_depth : Within n.p.keel (n.depth n.fin) n.p.Rf

end Needle

/-! ## Unrolling a stack -/

namespace Clocked

variable {R : ℝ → ℝ} {G : ℝ} {I : Set ℝ} (h : Clocked R G I)
include h

theorem pos {t : ℝ} (ht : t ∈ I) : 0 < R t :=
  zero_lt_one.trans_le (h.one _ ht)

theorem speed (x) (hx : x ∈ I) : |deriv R x / R x| ≤ G := by
  rw [abs_div, abs_of_pos (h.pos hx), div_le_iff₀ (h.pos hx)]
  exact h.rate _ hx

/-- Depths are comparable on short time scales. -/
theorem ratio (hI : Convex ℝ I) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I)
    (le : G * |t - s| ≤ 1) :
    R t ≤ 3 * R s := by
  have hd x (hx : x ∈ I) :=
    ((h.smooth.differentiable (by simp) x).hasDerivAt.log (h.pos hx).ne')
  have lip := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt) h.speed hs ht
  change |Real.log (R t) - Real.log (R s)| ≤ _ at lip
  rw [← div_le_iff₀ (h.pos hs), ← Real.exp_log (div_pos (h.pos ht) (h.pos hs)),
    Real.log_div (h.pos ht).ne' (h.pos hs).ne']
  exact (Real.exp_le_exp.mpr ((le_abs_self _).trans (lip.trans le))).trans
    Real.exp_one_lt_three.le

end Clocked

namespace Unroll

/-- A depth clock (globally), with specified end values. -/
structure Dial (R : ℝ → ℝ) (G a z d e : ℝ) : Prop extends Clocked R G univ where
  left (t) : t ≤ a → R t = d
  right (t) : z ≤ t → R t = e

/-- A falling dial. -/
structure Drop (R : ℝ → ℝ) (G a z d e : ℝ) : Prop extends Dial R G a z d e where
  anti : Antitone R

end Unroll

/-- Unwind from level hi down to lo, with uniform control even for long runs.

* `f i` : prescribed reference pose at level i.
* `M` : ambient motion on the interval, certified on the needle's budget.
  Thus the pose of this run at time u is `M u ∘ f hi`.
* `drop` : a nonincreasing depth clock over this run.
* `factor` : at every time the pose and dial are close to those of some level
  (pose difference measured by the price of a map).
* At the very end, reach the low reference pose on the nose, as well as the low depth.

No monotonicity requirement on the paths/assigned levels themselves. E.g.,
allows closed excursions and angular symmetrizations. When we use such an
unrolling to bound the derivative of a pose transition within this run—even
between arbitrary intermediate times—we'll compare via the two reference
poses, paying for their transition with depth ratio.
-/
structure Unroll (n : Needle) (P : ℝ) (f : ℕ → R3 → R3) (depth : ℕ → ℝ)
    (lo hi : ℕ) (a z : ℝ) (R : ℝ → ℝ) (M : Motion) : Prop where
  order : lo ≤ hi
  event : n.Event a z M
  drop : Unroll.Drop R n.p.geom a z (depth hi) (depth lo)
  endpoint (x) : M z (f hi x) = f lo x
  factor (u : ℝ) (hu : u ∈ Icc a z) : ∃ i ∈ Icc lo hi,
    Within P (R u) (depth i) ∧
      ∃ F : Motion, F.Bound P ∧ ∀ x, M u (f hi x) = F 0 (f i x)

/-! ## Replay interface -/

namespace Needle
variable (n : Needle)

/-- Replay input: unwind between the chosen levels of the split stack. -/
structure ReplayOK : Prop extends Unroll n n.p.geom (fun i => n.stack i 1)
    n.depth n.fin n.is n.s n.f n.R n.M where
  begin_time : 0.27 ≤ n.s
  duration : n.p.geom⁻¹ ≤ n.f - n.s
  end_time : n.f ≤ 0.30

/-- Needle conditions. In addition require `Aperture`. -/
structure OK : Prop extends n.GeoOK, n.ReplayOK

/-- How a plan for the layer is to agree with the replay. -/
structure Relates (pre : Motion) (P : Plan) : Prop where
  event : n.Event start n.s pre
  L : P.L = n.L
  s : P.s = n.s
  f : P.f = n.f
  H : P.H = fun t => periodize n.L ((pre.trans n.M).velocity t)
  dom : P.T.dom = n.T.dom
  per : P.T.per = n.T.per
  core : P.core = n.T.core
  A : P.A = n.T.room false
  B : P.B = n.T.room true
  depth : EqOn P.R n.R (Icc n.s n.f)
  replay : ∀ u ∈ Icc n.s n.f, EqOn (P.T.F u) (n.replay u) n.T.dom

end Needle

/-!
## Frequency exit port

Placement at release: the straight window of the bent circular
chart sits at the origin and Cartesian $y=Y+Z$. Coordinates here are
usually **physical lengths** (including the lifted longitude, period $δ$).
To convert from cell lengths multiply all coordinates by $h$.

Orientation: like the geometric-model axes; high carriers needed in the
**left** room ($A$). Thus pilot parking is by slide to the left.
-/

/-- Purification exit time. -/
def release : ℝ := 0.2

/-- Target for pilot parking. -/
def TierBudgets.pilot (p : TierBudgets) : R3 := (-p.tierBudget 35000) • unitVec 0

theorem TierBudgets.norm_pilot (p : TierBudgets) : ‖p.pilot‖ = p.tierBudget 35000 := by
  rw [pilot, norm_smul, norm_unitVec, mul_one, norm_neg, Real.norm_of_nonneg (by payfund [])]

/-- Geometry at the handoff between purification and main winding excursion. -/
structure Port where
  δ : ℝ
  h : ℝ
  bend : Motion

namespace Port
variable (d : Port)

/-- Placement from physical lengths. -/
def place (x : R3) := d.bend 1 (d.δ • volumeCoordinates (d.δ⁻¹ • x))

/-- Placement from cell lengths. -/
def cell (x : R3) := d.place (d.h • x)

def dome := tube d.δ d.δ

def chart : Chart := ⟨d.dome, d.δ, fun _ => 1, fun _ => d.place⟩

/-- Horizontal unit from circular model room to exit. Placement
uses four successive resizes by factor four. Room center separation
in port involves $4e$. -/
def e := d.δ / 4096

def period := d.δ / d.h

def Sc := d.h ^ (-1.5 : ℝ)

attribute [trop_rule] e.eq_1 period.eq_1 Sc.eq_1

structure OK (p : TierBudgets) : Prop where
  size : Within (p.tierBudget 30500) d.δ 1
  cell : Within (p.tierBudget 30500) d.h p.h₀

  move : d.bend.IsMove
  supp : d.bend.SupportedIn (closedBall 0 (p.tierBudget 31000))
  bound : d.bend.Bound (p.tierBudget 31000)
  chart : ChartBound d.chart univ (p.tierBudget 31200)
  first (x : R3) (hx : x ∈ d.dome) : d.place x 0 = x 0
  axis (x y : R3) (hx : x ∈ d.dome) (hy : y ∈ d.dome)
      (h : x 1 = y 1) (h' : x 2 = y 2) :
    d.place x - d.place y = x - y
  window (x : R3) (hx : x ∈ d.dome) (hz : |x 2| ≤ 0.05 * d.δ) :
    d.place x = !₂[x 0, x 1 + x 2, x 2]

end Port

/-- What the geometric layout consumes from the purifier, for attaching its
motions (including spectator storage through the purifier). -/
abbrev Purification (p : TierBudgets) (b : Booth) :=
  (b.budget (p.tierBudget 45000)).Event start release

end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
