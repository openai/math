module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular

/-!
# Pocket preliminaries and reading chart coordinates

Further geometry vocabulary for annulus pockets (ADS `dann`):
* Variant of the frame with timelike instead of null first vector.
* Normal bending at meridian tangency; reading a curvature profile and metric.
* A reader of inverse annulus coordinates, ambiguous modulo deck.
  This helps descend deck-invariant data to ordinary spacetime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide

namespace D.Geo

/-! ## Orthogonal frame -/

namespace Meridian

/-- Orthonormal frame in coordinate order. -/
def ortho {R : Type} [Field R] [Roots R] (g : Mat R) : Mat R :=
  Matrix.of fun i j => ![et g, ez g, ex g, ey g] j i

open scoped Matrix

structure IsOrtho [Zoom] (g : Mat K) : Prop where
  basis : (ortho g)ᵀ * g * ortho g = mink
  bound (i j) : |ortho g i j - (1 : Mat K) i j| ≤ 0.01
  et_x : ortho g 2 0 = 0
  et_y : ortho g 3 0 = 0
  ez (i) : i ≠ 1 → ortho g i 1 = 0
  ey : ortho g 2 3 = 0

end Meridian

open Meridian in
class OrthoTheory : Prop where
  isOrtho [Zoom] {g : Mat K} (h : Close g) :
    IsOrtho g
  arc [Zoom] {g : K → Mat K} (hg : Arc g) (h : ∀ t ∈ delta, Close (g t)) :
    Arc (fun t => ortho (g t))
  reads [Zoom] {g : Mat K} {r : Hy (Mat ℝ)} (hg : Reads g r)
      (h : Close g) :
    Reads (ortho g) (ortho r)

/-! ## Meridian bending and metric -/

section
variable [Zoom]

/-- At y on depth zero: minus one half of the depth acceleration
of a meridional null tangent, relative to pocket Y-motion. The
motion is depth-tangent to first order, making this a scaled
second derivative with no linear correction. -/
def bend (b : Ann K) (y : K) : K :=
  let q := ![0, 0, 0, y]
  let v := forward (b.gPocket q) false 0
  connection b.gPocket q v 2 / (2 * v 3 ^ 2)

structure BendOK (b : Ann K) (w : ℝ) : Prop where
  range {y} : b.Pocket (y / b.a) → bend b y ∈ Set.Icc 0.499 0.501
  rate : Rate (1e5 * w) Set.univ (bend b)
  rev (y) : bend b (-y) = bend b y
  turn (y) {v} : Turn v → bend b (y + b.a * v) = bend b y

end

/-- Reader from an annulus and a small scale. -/
structure Porch where
  metric : Ann ℝ → ℝ → Vec ℝ → Mat ℝ
  curvature : Ann ℝ → ℝ → ℝ → ℝ

structure Porch.Renders (p : Porch) [Zoom] (b : Ann K) (w : ℝ)
    (r : Hy (Ann ℝ)) (s : Hy ℝ) : Prop where
  metric : ModelsOn b.gPocket (p.metric r s) {q | High (100*w) (q 2)}
  curvature : ModelsOn (bend b) (p.curvature r s) Set.univ

structure Porch.Valid (p : Porch) : Prop where
  renders : ∀ [Zoom] {b : Ann K} {w : ℝ} {r : Hy (Ann ℝ)},
    b.Regular w → b.Link r → ∀ {σ : K} {s : Hy ℝ} {d : ℝ},
    Reads σ s → ExactPrice d σ → 0 < d → 1e6 * w ≤ d →
    p.Renders b w r s

end D.Geo

/-! ## Reading a chart point -/

namespace T.Glide.Spine

namespace Guess

abbrev V := Fin 4 → ℝ

def center (i : Bool) : ℝ := if i then Real.pi else 0

def clamp (x : ℝ) : ℝ := min 8 (max (-8) x)

def trial (pitch : V → ℝ) (unchart : (ℝ × ℝ) → V → V)
    (x : V) (a : Bool × Bool) : V :=
  let q := unchart (center a.1, center a.2) x
  ![x 0, clamp (q 1), pitch x, clamp (q 3)]

def cost (x y : V) : ℝ := ∑ i, |x i - y i|

def best (f : Bool × Bool → ℝ) : Bool × Bool :=
  (Finset.exists_min_image Finset.univ f Finset.univ_nonempty).choose

def read (pitch : V → ℝ) (chart : V → V) (unchart : (ℝ × ℝ) → V → V) (x : V) : V :=
  let t := trial pitch unchart x
  t (best fun a => cost x (chart (t a)))

end Guess

/-- Raw reader of chart coordinates from a Cartesian point.
Try a few center pairs in the inverse chart, clip to avoid
non-moderate outputs, and test by mapping forwards. -/
def anyRaw (r : Spine ℝ) : (Fin 4 → ℝ) → Fin 4 → ℝ :=
  Guess.read r.pitch r.chart r.unchart

end T.Glide.Spine

namespace D.Geo

class Locate : Prop where
  bend_ok [Zoom] {b : Ann K} {w : ℝ} : b.Regular w → BendOK b w
  porch : ∃ p : Porch, p.Valid

  read [Zoom] {b : Spine K} {w : ℝ} (hb : b.Regular w)
      {r : Hy (Spine ℝ)} (h : b.Link r)
      {x : Vec K} (hx : x ∈ b.tube) {xr : Hy (Vec ℝ)} (hR : Reads x xr) :
    ∃ q ∈ b.band, b.chart q = x ∧ Reads q (r.anyRaw xr)

  reader [Zoom] {b : Spine K} {w : ℝ} (hb : b.Regular w) :
    ∃ f : Hy (Vec ℝ → Vec ℝ), ∀ x ∈ b.tube, ∀ {xr : Hy (Vec ℝ)}, Reads x xr →
      ∃ q ∈ b.band, b.chart q = x ∧ Reads q (f xr)

end D.Geo

namespace T.Glide.Spine
open D.Geo

variable [Locate] [Zoom] {b : Spine K} {w : ℝ}

theorem Link.reads_anyRaw {r : Hy (Spine ℝ)} (h : b.Link r)
    (hb : b.Regular w)
    {x : Vec K} (hx : x ∈ b.tube) {xr : Hy (Vec ℝ)} (hR : Reads x xr) :
    ∃ q ∈ b.band, b.chart q = x ∧ Reads q (r.anyRaw xr) :=
  Locate.read hb h hx hR

theorem Regular.exists_reader (hb : b.Regular w) :
    ∃ f : Hy (Vec ℝ → Vec ℝ), ∀ x ∈ b.tube, ∀ {xr : Hy (Vec ℝ)}, Reads x xr →
      ∃ q ∈ b.band, b.chart q = x ∧ Reads q (f xr) :=
  Locate.reader hb

theorem Regular.liftsOn_tube (hb : b.Regular w)
    {A R : Type} [Reps A R] {g : Vec K → A}
    (h : LiftsOn (g ∘ b.chart) b.band) :
    LiftsOn g b.tube := by
  obtain ⟨f, hf⟩ := hb.exists_reader
  obtain ⟨m, hm⟩ := h
  refine ⟨m ∘ f, ?_⟩
  intro x hx xr hr
  obtain ⟨q, hq, rfl, hv⟩ := hf x hx hr
  exact hm hq hv

end T.Glide.Spine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
