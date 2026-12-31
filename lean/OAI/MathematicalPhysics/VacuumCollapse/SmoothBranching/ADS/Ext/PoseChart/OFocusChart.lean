module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw

/-!
# Boosted pose coordinates

The Penrose boosts used in bchirp (especially for the singular block of
the symbol), accommodated here to the optical patches of breact. Also
useful for optical-primitive estimates.

Coordinates are total functions with chart properties only in the
regime of good geometry. It's useful that they're given without reference
to the various margins; we can define them for any wing and any anchor
launch and strip offset. The regime used here is that of a very small boost
parameter, allowing a broad disc in the transverse variables.

The boost is about a *ruling*, not just a point; the analysis applies for
a full range of the ruling time. In this file, access to estimates goes
through the `PoseChart.Theory` contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc DSL

section

variable [Zoom]

/-- A pose chart: wing, center offset and launch, boost parameter. -/
structure PoseChart where
  f : Wing K
  z : K
  l : Launch K
  β : K

namespace PoseChart

open Wing Stave
open scoped Matrix

/-! ## Coordinates -/

/-- Transverse part (first three coordinates). -/
def trans (y : K4) : Launch K := fun i => y i.castSucc

/-- A point on the center axis. -/
def axis (t : K) : K4 := Pi.single 3 t

variable (c : PoseChart)

/-- Offset at another launch on the same leaf. -/
def leaf (l : Launch K) : K :=
  c.z + (c.f.theta l - c.f.theta c.l)

/-- Coordinate equations: optical function increment and displacement of
the two screen coordinates. -/
def Root (ζ l : Launch K) : Prop :=
  c.f.u (c.leaf l) l = c.f.u c.z c.l + c.β ^ 2 * ζ 0 ∧
  ∀ i : Fin 2, l i.succ = c.l i.succ + c.β * ζ i.succ

/-- Select a root as close as possible to the center launch. -/
def Best (ζ l : Launch K) : Prop :=
  c.Root ζ l ∧
    ∀ l', c.Root ζ l' → ∀ p, Price p (l' - c.l) → Price p (l - c.l)

/-- The launch at a transverse coordinate (by local inversion, under
appropriate hypotheses). -/
def L (ζ : Launch K) : Launch K :=
  Classical.epsilon (c.Best ζ)

theorem best_L (ζ : Launch K) (h : ∃ l, c.Best ζ l) : c.Best ζ (c.L ζ) := by
  unfold L
  exact Classical.epsilon_spec h

def offset (ζ : Launch K) : K := c.leaf (c.L ζ)

/-- Coordinates. -/
def a (y : K4) : Coord K := (c.L (trans y), y 3)

def Z (y : K4) : K := c.offset (trans y)

/-- Chart position. -/
def hit (y : K4) : K4 := c.f.hit (c.Z y) (c.a y)

/-- Frame at a chart position. -/
def frame (y : K4) : M4 := c.f.frame 0 (c.Z y) (c.a y)

/-- Boost multipliers. -/
def weights (β : K) : K4 :=
  fun i => if i = 0 then β ^ 2 else if i = 3 then 1 else β

/-- Boost matrix, Rosen order. -/
def boost (β : K) : M4 := Matrix.diagonal (weights β)

/-- Chart Jacobian. -/
def jac (y : K4) : M4 := c.frame y * boost c.β

theorem leaf_self : c.leaf c.l = c.z := by simp [leaf]

theorem L_zero : c.L 0 = c.l := by
  have h : c.Root 0 c.l := by simp [Root, leaf_self]
  have h' : c.Best 0 (c.L 0) :=
    c.best_L 0 ⟨_, h, fun _ _ _ _ => by simp⟩
  exact eq_of_price fun p => h'.2 _ h p (by simp)

theorem offset_zero : c.offset 0 = c.z := by
  rw [offset, L_zero, leaf_self]

theorem axis_end (t : K) : axis t 3 = t := Pi.single_eq_same ..

theorem trans_axis (t : K) : trans (axis t) = 0 := by
  funext i
  exact Pi.single_eq_of_ne (M := fun _ => K) i.castSucc_ne_last t

theorem a_axis (t : K) : c.a (axis t) = (c.l, t) := by
  rw [a, trans_axis, L_zero, axis_end]

theorem Z_axis (t : K) : c.Z (axis t) = c.z := by
  rw [Z, trans_axis, offset_zero]

theorem hit_axis (t : K) : c.hit (axis t) = c.f.hit c.z (c.l, t) := by
  rw [hit, Z_axis, a_axis]

/-! ## Geometry on the chart -/

def pol (y : K4) : M2 := c.f.pol (c.Z y) (c.a y)

def w (y : K4) : M2 := c.f.w (c.Z y) (c.a y)

def mask (ratio : K) (ζ : Launch K) : K :=
  c.f.mask ratio (c.offset ζ) (c.L ζ)

variable (g : K4 → M4)

/-- Unboosted pulled metric. -/
def metric (y : K4) : M4 := c.f.metric g 0 (c.Z y) (c.a y)

/-- Rosen model: retain just the screen with the standard null block.
We zero the other entries in the zeroth row and column. -/
def model (y : K4) : M4 := Matrix.of fun i j =>
  if (i = 0 ∧ j ≠ 3) ∨ (i ≠ 3 ∧ j = 0) then 0 else c.metric g y i j

def screen (y : K4) : M2 := (c.metric g y).submatrix ys ys

def quarter (y : K4) : K := Wing.quarter (c.screen g y)

/-- Boosted metric. -/
def pulled (y : K4) : M4 :=
  (c.β ^ 2)⁻¹ • ((c.jac y)ᵀ * g (c.hit y) * c.jac y)

/-- Signed density in this operation. -/
def density (y : K4) : K :=
  (c.β ^ 4)⁻¹ * (c.jac y).det * volume (g (c.hit y))

/-! ## The bright cell -/

/-- Transverse disc always used in these estimates. -/
def panel (h : ℝ) : Set (Launch K) :=
  {ζ | High (-h / 4) ζ}

def Lit (t : K) : Prop :=
  Bright (c.f.chart.light (c.l, t))

/-- Cell sweeping out the full range with bright light.
This tests the center light level (same ruling time). -/
def cell (h : ℝ) : Set K4 :=
  {y | trans y ∈ panel h ∧ c.Lit (y 3)}

/-- Conditioning fee and width used for the ruling time. -/
def fee (r : Gear) : ℝ := 10 ^ 6 * r.b

/-- A part of a cell, through all transverse coordinates in the panel
and a disc of ruling times. -/
def strip (r : Gear) (h : ℝ) (t : K) : Set K4 :=
  {y | trans y ∈ panel h ∧ y 3 ∈ disc (fee r) t}

/-- Regular field in the cell. -/
structure Smooth {A R : Type} [Reps A R] [Arcs A]
    (r : Gear) (h : ℝ) (f : K4 → A) : Prop where
  lifts : LiftsOn f (c.cell h)
  hol {t} : c.Lit t → Hol f (strip r h t)

/-- Regular, with size bounded by geometry fees only and small
variation (at a power of the boost parameter) from the axis. -/
structure Light {A R : Type} [Reps A R] [Arcs A] [Prices A] [Sub A]
    (r : Gear) (h : ℝ) (f : K4 → A) : Prop
    extends c.Smooth r h f where
  price {y} : y ∈ c.cell h → Price (-fee r) (f y)
  drift {y} : y ∈ c.cell h → Price (h / 4) (f y - f (axis (y 3)))

/-- Estimates and identities for this chart, boost `β` of price `h`. -/
structure Valid (r : Gear) (h : ℝ) : Prop where
  /- Transverse -/
  L_hol : Hol c.L (panel h)
  L_lifts : LiftsOn c.L (panel h)
  L_near {ζ} : ζ ∈ panel h → Price (h / 2) (c.L ζ - c.l)
  offset_hol : Hol c.offset (panel h)
  offset_lifts : LiftsOn c.offset (panel h)
  offset_near {ζ} : ζ ∈ panel h → Price (h / 2) (c.offset ζ - c.z)
  band {ζ} : ζ ∈ panel h → c.offset ζ ∈ r.band (-19 / 20) (19 / 20)
  root {ζ} : ζ ∈ panel h → c.Root ζ (c.L ζ)
  mask_hol (ratio) : Hol (c.mask ratio) (panel h)
  mask_shift (ratio) {ζ} : ζ ∈ panel h → Price (h / 2)
    (c.mask ratio ζ - c.mask ratio 0 - ratio * c.β ^ 2 * ζ 0)

  /- Frame -/
  strip_sub {t} : c.Lit t → strip r h t ⊆ c.cell h
  bright {y} : y ∈ c.cell h → Bright (c.f.chart.light (c.a y))
  pose {y} : y ∈ c.cell h → c.f.Pose r g (c.Z y) (c.a y)
  hit : c.Smooth r h c.hit
  hit_near {y} : y ∈ c.cell h → Price (h / 4) (c.hit y - c.hit (axis (y 3)))
  dif_hit {y} : y ∈ c.cell h → ∀ v, difZ c.hit y v = c.jac y *ᵥ v
  frame : c.Light r h c.frame
  frame_inv : c.Light r h (fun y => (c.frame y)⁻¹)
  frame_low {y} : y ∈ c.cell h → Low (fee r) (c.frame y).det
  jac : c.Light r h c.jac
  jac_inv : c.Smooth r h (fun y => (c.jac y)⁻¹)
  jac_inv_price {y} : y ∈ c.cell h → Price (-2 * h - fee r) (c.jac y)⁻¹
  jac_det (y) : (c.jac y).det = c.β ^ 4 * (c.frame y).det

  /- Fields -/
  metric : c.Light r h (c.metric g)
  screen : c.Light r h (c.screen g)
  screen_inv : c.Light r h (fun y => (c.screen g y)⁻¹)
  quarter : c.Light r h (c.quarter g)
  quarter_inv : c.Light r h (fun y => (c.quarter g y)⁻¹)
  quarter_pos {y} : y ∈ c.cell h → 0 < c.quarter g y
  pol : c.Light r h c.pol
  w : c.Light r h c.w

  /- Boosted -/
  density : c.Light r h (c.density g)
  density_inv : c.Light r h (fun y => (c.density g y)⁻¹)
  density_low {y} : y ∈ c.cell h → Low (fee r) (c.density g y)
  density_eq (y) : c.density g y = (c.frame y).det * volume (g (c.hit y))
  model : c.Light r h (c.model g)
  model_inv : c.Light r h (fun y => (c.model g y)⁻¹)
  model_low {y} : y ∈ c.cell h → Low (fee r) (c.model g y).det
  pulled : c.Light r h (c.pulled g)
  pulled_inv : c.Light r h (fun y => (c.pulled g y)⁻¹)
  pulled_low {y} : y ∈ c.cell h → Low (fee r) (c.pulled g y).det
  rosen {y} : y ∈ c.cell h → ∀ i, c.pulled g y 3 i = if i = 0 then -1 else 0
  near {y} : y ∈ c.cell h → Price (h / 2) (c.pulled g y - c.model g y)

end PoseChart

end

namespace PoseChart

open Wing Stave

/-- Contract. Validity of the boosted chart, under the stave quality
hypothesis, brightness at some time, and appropriate offset and boost. -/
class Theory : Prop where
  valid [Zoom] {ρ : Type} [Finite ρ] {r : Gear}
      {g : (ρ → K) → K4 → M4} {s : (ρ → K) → Stave K}
      (quality : Stave.Quality r g s) (v : ρ → K) (e : Bool)
      {c : PoseChart} {h : ℝ} (wing : c.f = (s v).wing e)
      (band : c.z ∈ r.band (-9 / 10) (9 / 10))
      (light : ∃ t, c.Lit t)
      (boost : ExactPrice h c.β) (sep : 10 ^ 6 * r.pitch ≤ h) :
      c.Valid (g v) r h

end PoseChart

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
