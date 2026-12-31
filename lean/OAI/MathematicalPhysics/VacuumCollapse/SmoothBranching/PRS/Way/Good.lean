module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Safe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Inlet

/-!
# Through-ray optics — the good geometry

Here is the interface to the exact geometry, for smooth stations.
It is used by the WKB construction and the subsequent control analysis.

* `Foot`: at each active origin we have the two zoom frames (affine and node).
* `Rays`: each label gives one through-ray, extending beyond each chamber field.
* `Optics`: Eulerian lane variables, phase covector and density laws.
* `Patches`: diamonds in the origin chamber match the zoom fans exactly.
* `Repeat`, `Good`: further properties, including literal echo of inlet data.
  Use the projections, e.g. `Good` gives everything in `Optics` too.
* `Patch`, `API`: protecting finite extents, and agreement from metric agreement.

We use structures of properties because we want to freeze this interface,
including much of the toolkit of lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Stab.Port Stab.Laser.Ray Stab.Laser.Polar.Reef EAlg
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable (W : Way)

/-! ## Frames -/

/-- Rotation from vertex chart coordinates to affine zoom coordinates. -/
def turn (i : UnitID) : Mat 4 4 := jacmat (W.zoom i ∘ W.chart i) 0

structure Foot : Prop extends W.Sound where
  cd : Cyl.IsCd ∞ W.g
  met_cd (b) : ContDiff ℝ ∞ (W.met b)
  node_good {i} : W.has i → (W.node i).Good (W.met i.origin)
  axis {i} (hi : W.has i) {s} : |s| ≤ 2 →
    (W.node i).Axis (W.met i.origin) (W.ζ i * s)
  turn_orth {i} : W.has i → (W.turn i)ᵀ * W.turn i = 1
  turn_time {i} : W.has i → ∀ z, (W.turn i *ᵥ z) 0 = z 0
  stamp_cd {i} (hi : W.has i) {s} : |s| ≤ 2 → ContDiffAt ℝ ∞ (W.stamp i) s
  stamp_rate {i} (hi : W.has i) {s} : |s| ≤ 2 →
    deriv (W.stamp i) s ∈ Ioo (0.99999 * W.span i) (1.00001 * W.span i)
  stamp_mono {i} : W.has i → StrictMonoOn (W.stamp i) (Icc (-2) 2)
  stamp_err {i} (hi : W.has i) {s} : |s| ≤ 2 →
    |W.zoomTime i (W.stamp i s) - s| ≤ 0.00001 * |s|

  /- Through the tile (with a little room). -/
  chart_cd {i} (hi : W.has i) {z : V 4} : |z 0| ≤ 2 → ContDiffAt ℝ ∞ (W.chart i) z
  chart_ortho {i} (hi : W.has i) {s} : |s| ≤ 0.6 →
    pull (W.zoomG i (W.zoom i (W.chart i (tx s 0))))
      (jacmat (W.zoom i ∘ W.chart i) (tx s 0)) = eta 4
  loc_chart {i} (hi : W.has i) {z : V 4} : |z 0| ≤ 2 → W.loc i (W.chart i z) = z
  loc_cd {i} (hi : W.has i) {x : V 4} : |W.zoomTime i (x 0)| ≤ 1.2 → ContDiffAt ℝ ∞ (W.loc i) x
  chart_loc {i} (hi : W.has i) {x : V 4} : |W.zoomTime i (x 0)| ≤ 1.2 → W.chart i (W.loc i x) = x
  loc_time_err {i} (hi : W.has i) {x : V 4} : |W.zoomTime i (x 0)| ≤ 1.2 →
    |W.loc i x 0 - W.zoomTime i (x 0)| ≤ 0.00002 * |W.zoomTime i (x 0)|
  chart_dist {i} (hi : W.has i) {z} : ‖z‖ ≤ 1.2 →
    ‖W.zoom i (W.chart i z) - W.turn i *ᵥ z‖ ≤ 0.01 * ‖z‖
  loc_dist {i} (hi : W.has i) {x} : ‖W.zoom i x‖ ≤ 1.2 →
    ‖W.loc i x - (W.turn i)ᵀ *ᵥ W.zoom i x‖ ≤ 0.01 * ‖W.zoom i x‖
  chart_bound {i} (hi : W.has i) {z} : ‖z‖ ≤ 1.2 → ‖W.zoom i (W.chart i z)‖ ≤ 2 * ‖z‖
  loc_bound {i} (hi : W.has i) {x} : ‖W.zoom i x‖ ≤ 1.2 → ‖W.loc i x‖ ≤ 2 * ‖W.zoom i x‖

  /- Label-time proper. -/
  label_time {i} (hi : W.has i) {l} : l ∈ W.labels i → |l.1 / W.ζ i| < 4 * tw
  label_dir {i} (hi : W.has i) {l} : l ∈ W.labels i → rad l.2 < 4 * W.w i
  clock_cd {i} (hi : W.has i) {l} : l ∈ W.labels i → ContDiffAt ℝ ∞ (W.clock i) l.1
  clock_zoom {i} (hi : W.has i) {l} : l ∈ W.labels i →
    |W.zoomTime i (W.clock i l.1)| < 5 * tw

/-! ## Rays -/

/-- Overlap radius range (closed radial bounds to work through both ends). -/
def sleeve := Icc (Flight.invR 0.138) 0.138

/-- Wide footprint of a packet. Used only for clearance beyond the
label aperture (and beyond the zoom tile). -/
def footprint (i : UnitID) : Set (V 4) :=
  putAt i.origin '' {x | ‖W.zoom i x‖ ≤ 2} ∪
  {x | ∃ b l t, W.size i l ≤ 20 ∧ W.start b i l ≤ t ∧ putAt b (W.place b i l t) = x}

structure Rays : Prop extends W.Foot where
  /- Through the overlap and through both chambers. -/
  ok {i} (hi : W.has i) {l} : W.size i l ≤ 20 → Flight.OK W.g i.origin (W.spot i l)
  clearance {i j} : W.has i → W.has j → i ≠ j → Disjoint (W.footprint i) (W.footprint j)
  start_cd (b) {i} (hi : W.has i) {l} : W.size i l ≤ 16 → ContDiffAt ℝ ∞ (W.start b i) l
  sky_cd {b i} (hi : W.has i) {l t} : W.size i l ≤ 16 → W.start b i l ≤ t →
    ContDiffAt ℝ ∞ (Function.uncurry (W.sky b i)) (l, t)
  place_cd {b i} (hi : W.has i) {l t} : l ∈ W.labels i → W.start b i l ≤ t →
    ContDiffAt ℝ ∞ (Function.uncurry (W.place b i)) (l, t)
  home {i} (hi : W.has i) {l t} : l ∈ W.labels i → W.start i.origin i l ≤ t →
    W.sky i.origin i l t = (W.spot i l).atTime (W.met i.origin) t
  vertex {i} (hi : W.has i) {l} : l ∈ W.labels i →
    W.place i.origin i l (W.clock i l.1) = W.center i l.1
  through {b i} (hi : W.has i) {l t u} : l ∈ W.labels i →
    W.start b i l < t → W.start b i l < u →
    Bichar.Through (W.met b) field t (W.sky b i l t).phase u
  follows {b i} (hi : W.has i) {l t u} : l ∈ W.labels i →
    W.start b i l < t → W.start b i l < u →
    W.sky b i l u = (W.sky b i l t).atTime (W.met b) u
  place_mem {b i} (hi : W.has i) {l t} : l ∈ W.labels i → W.start b i l < t →
    W.place b i l t ∈ field
  out_rad {i} (hi : W.has i) {l t} : l ∈ W.labels i → W.clock i l.1 ≤ t →
    rad (sp (W.place i.origin i l t)) < 0.11
  start_rad (b) {i} (hi : W.has i) {l} : l ∈ W.labels i →
    rad (sp (W.place b i l (W.start b i l))) = 0.138

  /- Each `reach` is a strict crossing time in the sleeve. -/
  reach_cd (b) {i} (hi : W.has i) {l r} : l ∈ W.labels i → r ∈ sleeve →
    ContDiffAt ℝ ∞ (Function.uncurry (W.reach b i)) (l, r)
  reach_anti (b) {i} (hi : W.has i) {l} : l ∈ W.labels i →
    StrictAntiOn (W.reach b i l) sleeve
  reach_lt {b i} (hi : W.has i) {l t r} : l ∈ W.labels i → r ∈ sleeve → W.start b i l ≤ t →
    (W.reach b i l r < t ↔ rad (sp (W.place b i l t)) < r)
  lt_reach {b i} (hi : W.has i) {l t r} : l ∈ W.labels i → r ∈ sleeve → W.start b i l ≤ t →
    (t < W.reach b i l r ↔ r < rad (sp (W.place b i l t)))
  reach_rad (b) {i} (hi : W.has i) {l r} : l ∈ W.labels i → r ∈ sleeve →
    rad (sp (W.place b i l (W.reach b i l r))) = r
  reach_swap (b) {i} (hi : W.has i) {l r} : l ∈ W.labels i → r ∈ sleeve →
    putAt b (W.place b i l (W.reach b i l r)) =
      putAt (!b) (W.place (!b) i l (W.reach (!b) i l (Flight.invR r)))
  reach_early {i} (hi : W.has i) {l r} : l ∈ W.labels i → r ∈ sleeve →
    W.reach i.origin i l r < W.blowTime i (-2)
  kick_window (b) {i} (hi : W.has i) {l t} : l ∈ W.labels i → |t - W.kick b i| ≤ W.span i →
    t ∈ Ioo (W.start b i l) (W.reach b i l 0.136)

  /- Nonsingular ray coordinates (off the vertex). -/
  jac_ne {b i} (hi : W.has i) {l t} : W.size i l ≤ 16 → W.start b i l < t →
    (b = i.origin → t ≠ W.clock i l.1) →
    (jacmat (W.map b i) (l.pack t)).det ≠ 0
  unique {b i l j l' x} : W.On b i l x → W.On b j l' x → i = j ∧ l = l'
  pass_open (b i) : IsOpen {p : Label × ℝ | W.Pass b i p.1 p.2}

/-! ## Optics -/

def orientation (b : Bool) (i : UnitID) : ℝ :=
  if b = i.origin then 1 else -1

structure Optics : Prop extends W.Rays where
  lanes_field (b) : W.lanes b ⊆ field
  lanes_open (b) : IsOpen (W.lanes b)
  on_lane {b x} : x ∈ W.lanes b → W.On b (W.index b x) (W.label b x) x
  label_eq {b i l x} : W.On b i l x → W.label b x = l
  index_eq {b i l x} : W.On b i l x → W.index b x = i
  proper_eq {b i l x} : W.On b i l x → W.proper b x = l.1
  phase_eq {b i l x} : W.On b i l x → W.phase b x = l.1 / W.ζ i
  near_on {b i l x} : W.On b i l x →
    ∀ᶠ y in 𝓝 x, W.On b i (W.label b y) y ∧ (W.Out b i (W.label b y) (y 0) ↔ W.Out b i l (x 0))

  /- Smooth on lanes. -/
  label_cd {b x} : x ∈ W.lanes b → ContDiffAt ℝ ∞ (W.label b) x
  proper_cd {b x} : x ∈ W.lanes b → ContDiffAt ℝ ∞ (W.proper b) x
  phase_cd {b x} : x ∈ W.lanes b → ContDiffAt ℝ ∞ (W.phase b) x
  k_cd {b x} : x ∈ W.lanes b → ContDiffAt ℝ ∞ (W.k b) x
  null_cd {b x} : x ∈ W.lanes b → ContDiffAt ℝ ∞ (W.nullVec b) x
  velocity_cd {b x} : x ∈ W.lanes b → ContDiffAt ℝ ∞ (W.velocity b) x
  flux_cd {b x} : x ∈ W.lanes b → ContDiffAt ℝ ∞ (W.flux b) x

  /- Eikonal equation and transport. -/
  k_sky {b i l x} : W.On b i l x →
    W.k b x = orientation b i • Sky.cov (W.met b) (W.sky b i l (x 0))
  grad_phase {b i l x} : W.On b i l x → grad (W.phase b) x = (W.ζ i)⁻¹ • W.k b x
  k_ne {b x} : x ∈ W.lanes b → W.k b x ≠ 0
  k_null {b x} : x ∈ W.lanes b → bil ((W.met b x)⁻¹) (W.k b x) (W.k b x) = 0
  null_ne {b x} : x ∈ W.lanes b → W.nullVec b x 0 ≠ 0
  null_pos {b i l x} : W.On b i l x → 0 < orientation b i * W.nullVec b x 0
  velocity_sky {b i l x} : W.On b i l x →
    W.velocity b x = tx 1 (Bichar.vel (W.met b x) (W.sky b i l (x 0)).2)
  deriv_place {b i l x} : W.On b i l x →
    HasDerivAt (W.place b i l) (W.velocity b x) (x 0)
  flux_pos {b x} : x ∈ W.lanes b → 0 < W.flux b x
  current_div {b x} : x ∈ W.lanes b → ∑ j, pd j (W.current b) x j = 0

  /- Overlap, in either direction. -/
  overlap_iff {b x} : x ∈ field →
    (putAt b x ∈ putAt (!b) '' field ↔ Flight.invR 0.138 < rad (sp x))
  on_swap {b i l x y} : W.On b i l x → y ∈ field → putAt b x = putAt (!b) y →
    W.On (!b) i l y ∧ ¬ W.Out b i l (x 0)
  phase_swap {b x y} : x ∈ W.lanes b → y ∈ field → putAt b x = putAt (!b) y →
    W.phase b x = W.phase (!b) y
  tile_own {i b j l x} : W.has i → b = i.origin → x ∈ W.tile i → W.On b j l x → i = j

/-! ## At the vertices -/

/-- Which leg. -/
def leg (b : Bool) (i : UnitID) (l : Label) (t : ℝ) : Half :=
  open scoped Classical in
  if W.Out b i l t then .out else .back

def passage (b : Bool) (i : UnitID) (l : Label) (s : Half) : Set ℝ :=
  {t | W.Pass b i l t ∧ W.leg b i l t = s}

/-- Exterior segment. -/
def stretch (b : Bool) (i : UnitID) (l : Label) (s : Half) : Set ℝ :=
  {t ∈ W.passage b i l s | W.place b i l t ∈ W.exterior b}

structure Patches : Prop extends W.Optics where
  diamond_open {i T} : W.has i → T ≤ maxT → IsOpen (W.diamond i T)
  diamond_tile {i T} : W.has i → T ≤ maxT → W.diamond i T ⊆ W.tile i
  diamond_loc {i T} : W.has i → T ≤ maxT → ∀ x ∈ W.diamond i T,
    W.loc i x ∈ dia T ∧ W.chart i (W.loc i x) = x

  /- Agreement with inlet geometry. -/
  inlet_core {i p} : W.has i → W.Wet i p → (W.inlet i p).Core
  inlet_fluxOK {i p} : W.has i → W.Wet i p → (W.inlet i p).FluxOK
  inlet_clock {i} (hi : W.has i) (p) {t} : |t| ≤ maxT →
    (W.inlet i p).c.clock t = W.zoomTime i (W.stamp i t)
  inlet_chart {i} (hi : W.has i) (p) {z : V 4} : |z 0| ≤ maxT →
    (W.inlet i p).c.chart z = W.zoom i (W.chart i z)
  inlet_toChart {i} (hi : W.has i) (p) {x} : x ∈ W.diamond i maxT →
    (W.inlet i p).c.toChart (W.zoom i x) = W.loc i x
  inlet_diamond {i} (hi : W.has i) (p) {T} : T ≤ maxT → ∀ x,
    W.zoom i x ∈ (W.inlet i p).c.diamond T ↔ x ∈ W.diamond i T
  inlet_hole {i} (hi : W.has i) (p x) : W.zoom i x ∈ (W.inlet i p).hole ↔ x ∈ W.hole i
  inlet_on {i} (hi : W.has i) (p s l) {x} : x ∈ W.diamond i maxT →
    ((W.inlet i p).On s (W.zoomLabel i l) (W.zoom i x) ↔
      W.On i.origin i l x ∧ W.leg i.origin i l (x 0) = s)
  inlet_phase {i l x} : W.On i.origin i l x → x ∈ W.diamond i maxT →
    ∀ p, (W.inlet i p).c.φ (W.leg i.origin i l (x 0)) (W.zoom i x) = W.phase i.origin x
  inlet_k {i l x} : W.On i.origin i l x → x ∈ W.diamond i maxT →
    ∀ p, (W.inlet i p).c.k (W.leg i.origin i l (x 0)) (W.zoom i x) =
      (W.basis i)ᵀ *ᵥ W.k i.origin x
  inlet_flux {i l x} : W.On i.origin i l x → x ∈ W.diamond i maxT →
    ∀ p, (W.inlet i p).flux (W.zoom i x) = W.ζ i ^ 2 * W.flux i.origin x

  /- Diamond crossing. -/
  diamond_axis {i l x} : W.On i.origin i l x → x ∈ W.diamond i maxT →
    sp (W.loc i x) ≠ 0
  diamond_segment {i l x T} : W.On i.origin i l x → T ≤ maxT → x ∈ W.diamond i T →
    ∀ t ∈ uIcc (W.clock i l.1) (x 0), W.place i.origin i l t ∈ W.diamond i T
  cone_width {i l x} : W.On i.origin i l x → x ∈ W.diamond i maxT →
    let z := W.loc i x
    |z 0 - (W.leg i.origin i l (x 0)).sign * rad (sp z)| ≤
      0.00005 * L + 0.001 * rad (sp z)
  cut_iff {i l x} : W.On i.origin i l x →
    (x ∈ W.exterior i.origin ↔
      let s := W.leg i.origin i l (x 0)
      0 < s.sign * (x 0 - W.cut i s))
  away_exterior {b i l x} : W.On b i l x → b ≠ i.origin → x ∈ W.exterior b
  seam_stretch {i} (hi : W.has i) {l} : l ∈ W.labels i → ∀ s,
    W.seam i s ∈ W.stretch i.origin i l s
  seam_diamond {i} (hi : W.has i) {l} : l ∈ W.labels i → ∀ s,
    W.place i.origin i l (W.seam i s) ∈ W.diamond i (8 * L)
  exterior_leg {i l x} : W.On i.origin i l x → x ∈ W.exterior i.origin →
    0.9 * L < (W.leg i.origin i l (x 0)).sign * W.zoomTime i (x 0)
  inlet_point {i} (hi : W.has i) (p) {l t} : l ∈ W.labels i →
    W.start i.origin i l < t → W.place i.origin i l t ∈ W.diamond i maxT →
    (W.inlet i p).point (W.zoomLabel i l) (W.zoomTime i t) = W.zoom i (W.place i.origin i l t)
  inlet_seam {i} (hi : W.has i) (p) {l} : l ∈ W.labels i → ∀ s,
    (W.inlet i p).seam s (W.zoomLabel i l) = W.zoom i (W.place i.origin i l (W.seam i s))
  short_diamond {i} (hi : W.has i) {l t} : l ∈ W.labels i → |W.zoomTime i t| ≤ 4 * L →
    W.place i.origin i l t ∈ W.diamond i (15 * L)
  short_bound {i} (hi : W.has i) {l t} : l ∈ W.labels i → |W.zoomTime i t| ≤ 4 * L →
    ‖W.loc i (W.place i.origin i l t)‖ ≤ 1.01 * |W.zoomTime i t| + 0.0001 * L

/-! ## Echo -/

section
open Cyl (shift)

/-- What repeats on shifting. `d` is in ticks. -/
structure Repeat (d : ℤ) : Prop where
  has (i) : W.has (i.shift d) ↔ W.has i
  met (b x) : W.met b (x + tx (shift d) 0) = W.met b x
  event {i} : W.has i → W.event (i.shift d) = W.event i + tx (shift d) 0
  time {i} : W.has i → W.time (i.shift d) = W.time i + shift d
  w {i} : W.has i → W.w (i.shift d) = W.w i
  ζ {i} : W.has i → W.ζ (i.shift d) = W.ζ i
  size {i} : W.has i → W.size (i.shift d) = W.size i
  labels {i} : W.has i → W.labels (i.shift d) = W.labels i
  zoomLabel {i} : W.has i → W.zoomLabel (i.shift d) = W.zoomLabel i
  relabel {i} : W.has i → W.relabel (i.shift d) = W.relabel i

  basis {i} : W.has i → W.basis (i.shift d) = W.basis i
  span {i} : W.has i → W.span (i.shift d) = W.span i
  center {i} : W.has i → ∀ t, W.center (i.shift d) t = W.center i t + tx (shift d) 0
  clock {i} : W.has i → ∀ t, W.clock (i.shift d) t = W.clock i t + shift d
  blow {i} : W.has i → ∀ X, W.blow (i.shift d) X = W.blow i X + tx (shift d) 0
  zoom {i} : W.has i → ∀ x, W.zoom (i.shift d) (x + tx (shift d) 0) = W.zoom i x
  turn {i} : W.has i → W.turn (i.shift d) = W.turn i
  chart {i} : W.has i → ∀ z, W.chart (i.shift d) z = W.chart i z + tx (shift d) 0
  loc {i} : W.has i → ∀ x, W.loc (i.shift d) (x + tx (shift d) 0) = W.loc i x
  diamond {i} : W.has i → ∀ T x,
    x + tx (shift d) 0 ∈ W.diamond (i.shift d) T ↔ x ∈ W.diamond i T
  hole {i} : W.has i → ∀ x, x + tx (shift d) 0 ∈ W.hole (i.shift d) ↔ x ∈ W.hole i
  seam {i} : W.has i → ∀ s, W.seam (i.shift d) s = W.seam i s + shift d
  inlet {i} : W.has i → W.inlet (i.shift d) = W.inlet i

  reach {i} (hi : W.has i) {l r} : W.size i l ≤ 16 → r ∈ sleeve → ∀ b,
    W.reach b (i.shift d) l r = W.reach b i l r + shift d
  start {i} (hi : W.has i) {l} : W.size i l ≤ 16 → ∀ b,
    W.start b (i.shift d) l = W.start b i l + shift d
  kick {i} : W.has i → ∀ b, W.kick b (i.shift d) = W.kick b i + shift d
  sky {i} (hi : W.has i) {b l t} : W.size i l ≤ 16 → W.start b i l ≤ t →
    W.sky b (i.shift d) l (t + shift d) = (W.sky b i l t).shift (shift d)
  place {i} (hi : W.has i) {b l t} : W.size i l ≤ 16 → W.start b i l ≤ t →
    W.place b (i.shift d) l (t + shift d) = W.place b i l t + tx (shift d) 0
  pass {b i l t} : W.Pass b (i.shift d) l (t + shift d) ↔ W.Pass b i l t
  on {b i l x} : W.On b (i.shift d) l (x + tx (shift d) 0) ↔ W.On b i l x
  out {b i l t} : W.has i → (W.Out b (i.shift d) l (t + shift d) ↔ W.Out b i l t)

  lanes {b x} : x + tx (shift d) 0 ∈ W.lanes b ↔ x ∈ W.lanes b
  exterior {b x} : x + tx (shift d) 0 ∈ W.exterior b ↔ x ∈ W.exterior b
  index {b x} : x ∈ W.lanes b → W.index b (x + tx (shift d) 0) = (W.index b x).shift d
  label {b x} : x ∈ W.lanes b → W.label b (x + tx (shift d) 0) = W.label b x
  phase {b x} : x ∈ W.lanes b → W.phase b (x + tx (shift d) 0) = W.phase b x
  k {b x} : x ∈ W.lanes b → W.k b (x + tx (shift d) 0) = W.k b x
  flux {b x} : x ∈ W.lanes b → W.flux b (x + tx (shift d) 0) = W.flux b x
  emission {i} : W.has i → ∀ Z x, W.emission (i.shift d) Z (x + tx (shift d) 0) = W.emission i Z x

end

/-! ## Good geometry -/

structure Good : Prop extends W.Patches where
  repeat_echo (z : ℤ) : W.Repeat (z * W.ticks)

  /- Open and connected segments on both legs. -/
  exterior_open (b) : IsOpen (W.exterior b)
  passage_open (b i l s) : IsOpen (W.passage b i l s)
  passage_interval (b i l s) : (W.passage b i l s).OrdConnected
  stretch_open (b i l s) : IsOpen (W.stretch b i l s)
  stretch_interval (b i l s) : (W.stretch b i l s).OrdConnected

  /- Local finiteness and compact apertures. -/
  range_compact {i} : W.has i → ∀ H, IsCompact (W.range i H)
  /-- If off a packet subaperture (excluding also the vertex) then off nearby. -/
  off {b i} (hi : W.has i) {x q} : x ∈ field → q < 16 →
    (b = i.origin → ∀ l, W.size i l ≤ q → x ≠ W.center i l.1) →
    (∀ l, W.size i l ≤ q → ¬ W.On b i l x) →
    ∀ᶠ y in 𝓝 x, ∀ l, W.size i l ≤ q → ¬ W.On b i l y
  /-- Off a family of subapertures in the exterior. Use with a bounded,
  for example repeating, horizon function. -/
  off_exterior {b x q} {H : UnitID → ℝ} : (∃ C, ∀ i, W.has i → H i ≤ C) →
    x ∈ W.exterior b → q < 16 →
    (∀ i l, W.size i l ≤ q → i.age (x 0) ≤ H i → ¬ W.On b i l x) →
    ∀ᶠ y in 𝓝 x, ∀ i l, W.size i l ≤ q → i.age (y 0) ≤ H i → ¬ W.On b i l y
  finite_age (x : V 4) (C : ℝ) :
    ∃ S : Set UnitID, S.Finite ∧ ∀ᶠ y in 𝓝 x, ∀ b i l, W.On b i l y → i.age (y 0) ≤ C → i ∈ S
  age_lower : ∃ c, ∀ i, W.has i → ∀ b l, l ∈ W.labels i → c ≤ i.age (W.start b i l)

/-! ## Agreement and protection -/

/-- The extent `H` amply covers the early ages on this packet. -/
structure Covers (i : UnitID) (H : ℝ) : Prop where
  one_le : 1 ≤ H
  sleeve_age (b l) : W.size i l ≤ 16 → ∀ r ∈ sleeve, i.age (W.reach b i l r) < H
  reached (b l) : W.size i l ≤ 16 → i.age (W.reach b i l Flight.enter) < H

/-- Agreement on a finite extent of a packet. Use `Stitch.patches`;
this gives also a patch in the other direction.
In particular the geometry input to the inlet is literally the same. -/
structure Patch (W' : Way) (i : UnitID) (H : ℝ) : Prop extends W.Stitch W' i H where
  range : W.range i H = W'.range i H
  ζ : W.ζ i = W'.ζ i
  time : W.time i = W'.time i
  event : W.event i = W'.event i
  basis : W.basis i = W'.basis i
  span : W.span i = W'.span i
  blow : W.blow i = W'.blow i
  zoom : W.zoom i = W'.zoom i
  tile : W.tile i = W'.tile i
  chart (z : V 4) : |z 0| ≤ 0.5 → W.chart i z = W'.chart i z
  loc (x : V 4) : |W.zoomTime i (x 0)| ≤ 0.4 → W.loc i x = W'.loc i x
  diamond {T} : T ≤ maxT → W.diamond i T = W'.diamond i T
  hole : W.hole i = W'.hole i
  seam : W.seam i = W'.seam i
  turn : W.turn i = W'.turn i
  inlet : W.inlet i = W'.inlet i

  covers : W.Covers i H
  size : W.size i = W'.size i
  labels : W.labels i = W'.labels i
  clock {l} : l ∈ W.labels i → W.clock i l.1 = W'.clock i l.1
  reach {l} : W.size i l ≤ 16 → ∀ b, ∀ r ∈ sleeve, W.reach b i l r = W'.reach b i l r
  start {l} : W.size i l ≤ 16 → ∀ b, W.start b i l = W'.start b i l
  kick (b) : W.kick b i = W'.kick b i
  sky {b l t} : W.size i l ≤ 16 → W.start b i l ≤ t → i.age t ≤ H →
    W.sky b i l t = W'.sky b i l t
  place {b l t} : W.size i l ≤ 16 → W.start b i l ≤ t → i.age t ≤ H →
    W.place b i l t = W'.place b i l t
  pass {b l t} : W.Pass b i l t ↔ W'.Pass b i l t
  out {b l t} : l ∈ W.labels i → (W.Out b i l t ↔ W'.Out b i l t)
  on {b l x} : i.age (x 0) ≤ H → (W.On b i l x ↔ W'.On b i l x)

  label {b l x} : W.On b i l x → i.age (x 0) ≤ H → W.label b x = W'.label b x
  phase {b l x} : W.On b i l x → i.age (x 0) ≤ H → W.phase b x = W'.phase b x
  k {b l x} : W.On b i l x → i.age (x 0) ≤ H → W.k b x = W'.k b x
  flux {b l x} : W.On b i l x → i.age (x 0) ≤ H → W.flux b x = W'.flux b x
  exterior {b l x} : W.On b i l x → i.age (x 0) ≤ H →
    (x ∈ W.exterior b ↔ x ∈ W'.exterior b)
  emission (Z x) : i.age (x 0) ≤ H → W.emission i Z x = W'.emission i Z x

class API : Prop where
  basisMatrix_cd {G} : Sliced G → ContDiffAt ℝ ∞ basisMatrix G
  basisMatrix_col {G} : Sliced G → ∀ i, i ≠ 1 → basisMatrix G i 1 = 0
  basisMatrix_pos {G} : Sliced G → 0 < basisMatrix G 0 0
  basisMatrix_ortho {G} : Sliced G → pull G (basisMatrix G) = eta 4
  basisMatrix_det {G} : Sliced G → (basisMatrix G).det ≠ 0

  patches {A B : Way} {i H} :
    A.Stitch B i H → A.Good → B.Good → A.Covers i H →
    A.Patch B i H ∧ B.Patch A i H

  /-- A mask protecting finite ray extents of this geometry,
  staying off all foreign rays of any sufficiently close extension. -/
  protect {A : Way} :
    A.Good → ∀ H, ∃ m : V 4 → ℝ, ∃ ε > 0,
      Cyl.Echo A.ticks m ∧ Cyl.IsCd ∞ m ∧
      (∀ i, A.has i → ∀ x ∈ A.range i H, m =ᶠ[𝓝 x] 1) ∧
      ∀ B : Way, B.Good → B.ticks = A.ticks →
        (∀ i, A.has i → B.has i ∧ B.node i = A.node i ∧ B.w i = A.w i) →
        Cyl.cdGauge 5 (B.g - A.g) ε →
        ∀ i, B.has i → ¬ A.has i → ∀ h, ∀ x ∈ B.range i h, m =ᶠ[𝓝 x] 0

export API (basisMatrix_cd basisMatrix_col basisMatrix_pos basisMatrix_ortho basisMatrix_det)

namespace Stitch
export API (patches)
end Stitch

namespace Good
export API (protect)
end Good

/-! ## Convenience lemmas -/

lemma sleeve_lo : Flight.invR 0.138 ∈ Ioo 0.113 0.114 := by
  constructor <;> norm_num [Flight.invR]

lemma sleeve_top : 0.138 ∈ sleeve :=
  ⟨sleeve_lo.2.le.trans (by norm_num), le_rfl⟩

lemma sleeve_mem {r : ℝ} (h : 0.114 ≤ r) (u : r ≤ 0.138) : r ∈ sleeve :=
  ⟨sleeve_lo.2.le.trans h, u⟩

lemma isOpen_field : IsOpen field :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

variable (i : UnitID)

lemma cd_size : ContDiff ℝ ∞ (W.size i) := by
  let p : V 2 → ℝ := fun x => (rad x / W.w i) ^ 2
  have hp : ContDiff ℝ ∞ p := by
    simp only [p, div_pow]
    exact contDiff_sq_rad.div_const _
  exact (((contDiff_fst.div_const _).div_const _).pow 2).add (hp.comp contDiff_snd)

lemma labels_open : IsOpen (W.labels i) :=
  isOpen_lt (W.cd_size i).continuous continuous_const

lemma inlet_size (p l) : (W.inlet i p).size (W.zoomLabel i l) = W.size i l := rfl

lemma zoomLabel_mem (p l) :
    W.zoomLabel i l ∈ (W.inlet i p).labels ↔ l ∈ W.labels i := Iff.rfl

lemma hole_diamond : W.hole i ⊆ W.diamond i (8 * L) :=
  image_mono fun z hz =>
    show |z 0| + 2 * rad (sp z) < 8 * L from by linarith only [hz.1, hz.2, L_pos]

lemma chart_center (s) : W.chart i (tx s 0) = W.center i (W.ζ i * s) := by
  simp [chart, center, Node.place, ← tx_smul]

lemma eight_le : 8 * L ≤ maxT := by unfold maxT; linarith only [L_pos]

lemma dia_small {z} (hz : z ∈ dia maxT) : ‖z‖ < maxT := by
  rw [← tx_sp z, norm_tx, Real.norm_eq_abs]
  apply max_lt (dia_time hz)
  change |z 0| + 2 * rad (sp z) < maxT at hz
  exact (norm_le_rad _).trans_lt (by linarith only [hz, abs_nonneg (z 0), rad_nonneg (sp z)])

variable (b : Bool) (l : Label)

lemma leg_out (t) : W.leg b i l t = .out ↔ W.Out b i l t := by
  unfold leg; split <;> simp_all

lemma leg_back (t) : W.leg b i l t = .back ↔ ¬ W.Out b i l t := by
  unfold leg; split <;> simp_all

lemma home_out (t) : W.Out i.origin i l t ↔ W.clock i l.1 < t :=
  and_iff_right rfl

lemma range_mono : Monotone (W.range i) := by
  rintro H H' h _ (h | ⟨b,l,t,hl,ht,ha,rfl⟩)
  · exact .inl h
  exact .inr ⟨b,l,t,hl,ht,ha.trans h,rfl⟩

variable {W b i l} {x : V 4} {t : ℝ}

lemma Covers.mono {H H'} (h : W.Covers i H) (hh : H ≤ H') : W.Covers i H' :=
  ⟨h.one_le.trans hh, (fun b l hl r hr => (h.sleeve_age b l hl r hr).trans_le hh),
    fun b l hl => (h.reached b l hl).trans_le hh⟩

lemma size_le (hl : l ∈ W.labels i) : W.size i l ≤ 16 :=
  (show W.size i l < 16 from hl).le

lemma Pass.in_range (h : W.Pass b i l t) {H} (ha : i.age t ≤ H) :
    putAt b (W.place b i l t) ∈ W.range i H :=
  .inr ⟨_, _, _, size_le h.small, h.after.le, ha, rfl⟩

lemma On.in_range (h : W.On b i l x) {H} (ha : i.age (x 0) ≤ H) :
    putAt b x ∈ W.range i H := by rw [← h.eq]; exact h.toPass.in_range ha

lemma tile_range (hx : x ∈ W.tile i) (H) : putAt i.origin x ∈ W.range i H :=
  .inl ⟨_, hx, rfl⟩

namespace Sound
variable (G : W.Sound)
include G

lemma relabel_zoomLabel (hi : W.has i) (l) :
    W.relabel i (W.zoomLabel i l) = l :=
  Prod.ext (mul_div_cancel₀ _ (G.ζ_pos hi).ne') rfl

lemma zoomLabel_relabel (hi : W.has i) (l) :
    W.zoomLabel i (W.relabel i l) = l :=
  Prod.ext (mul_div_cancel_left₀ _ (G.ζ_pos hi).ne') rfl

lemma relabel_mem (hi : W.has i) (p l) :
    W.relabel i l ∈ W.labels i ↔ l ∈ (W.inlet i p).labels := by
  rw [← W.zoomLabel_mem i p, G.zoomLabel_relabel hi]

lemma compact_labels (hi : W.has i) (c : ℝ) :
    IsCompact {l | W.size i l ≤ c} := by
  have hc := isCompact_closedBall (0 : Label) (Real.sqrt c * max (tw * W.ζ i) (W.w i))
  refine hc.of_isClosed_subset
    (isClosed_le (W.cd_size i).continuous continuous_const) ?_
  intro l hl
  change (l.1 / W.ζ i / tw) ^ 2 + (rad l.2 / W.w i) ^ 2 ≤ c at hl
  rw [show l.1 / W.ζ i / tw = l.1 / (tw * W.ζ i) by simp [div_eq_mul_inv, mul_assoc]] at hl
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left ..) (Real.sqrt_nonneg c))
    have h := Real.sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg _)).trans hl)
    rwa [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (mul_pos tw_pos (G.ζ_pos hi)),
      div_le_iff₀ (mul_pos tw_pos (G.ζ_pos hi))] at h
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right ..) (Real.sqrt_nonneg c))
    apply le_trans (norm_le_rad _)
    have h := Real.sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg _)).trans hl)
    rwa [Real.sqrt_sq (div_nonneg (rad_nonneg _) (G.w_pos hi).le), div_le_iff₀ (G.w_pos hi)] at h

lemma zoomTime_abs (hi : W.has i) (t) :
    |t - W.time i| = |W.zoomTime i t| * W.span i := by
  rw [zoomTime, abs_div, abs_of_pos (G.span_pos hi), div_mul_cancel₀ _ (G.span_pos hi).ne']

lemma time_in_slot (hi : W.has i) : i.age (W.time i) ∈ Ioo 0.11 (Real.log 2 - 0.11) :=
  G.time_slot hi _ (by rw [W.zoomTime_time]; norm_num)

end Sound

namespace Foot
variable (G : W.Foot)
include G

lemma clock_time (hi : W.has i) (hl : l ∈ W.labels i) :
    |W.clock i l.1 - W.time i| < 5 * tw * W.span i := by
  rw [G.zoomTime_abs hi]
  exact mul_lt_mul_of_pos_right (G.clock_zoom hi hl) (G.span_pos hi)

lemma clock_stamp (hi : W.has i) (s) :
    W.clock i s = W.stamp i (s / W.ζ i) := by
  rw [stamp, mul_div_cancel₀ _ (G.ζ_pos hi).ne']

lemma clock_in_slot (hi : W.has i) (hl : l ∈ W.labels i) :
    i.age (W.clock i l.1) ∈ Ioo 0.11 (Real.log 2 - 0.11) :=
  G.time_slot hi _ ((G.clock_zoom hi hl).le.trans (by norm_num [tw, L]))

lemma vertex_hole (hi : W.has i) (hl : l ∈ W.labels i) : W.center i l.1 ∈ W.hole i := by
  refine ⟨tx (l.1 / W.ζ i) 0, ⟨?_, ?_⟩, ?_⟩
  · exact (G.label_time hi hl).le.trans (by norm_num [tw, L])
  · rw [sp_tx, rad_zero]; norm_num [L]
  · rw [W.chart_center, mul_div_cancel₀ _ (G.ζ_pos hi).ne']

lemma cuts (hi : W.has i) (hl : l ∈ W.labels i) :
    W.cut i .back < W.clock i l.1 ∧ W.clock i l.1 < W.cut i .out := by
  rw [G.clock_stamp hi]
  have h := abs_lt.mp ((G.label_time hi hl).trans (show 4 * tw < L from by norm_num [tw, L]))
  have hb : (-L) ∈ Icc (-2) 2 := by constructor <;> norm_num [L]
  have he : L ∈ Icc (-2) 2 := by constructor <;> norm_num [L]
  have ht : l.1 / W.ζ i ∈ Icc (-2) 2 := ⟨hb.1.trans h.1.le, h.2.le.trans he.2⟩
  simpa [cut, Half.sign] using And.intro (G.stamp_mono hi hb ht h.1) (G.stamp_mono hi ht he h.2)

lemma seam_cuts (hi : W.has i) :
    W.seam i .back < W.cut i .back ∧ W.cut i .out < W.seam i .out := by
  constructor
  · apply G.stamp_mono hi
    · constructor <;> norm_num [Half.sign, L]
    · constructor <;> norm_num [Half.sign, L]
    · norm_num [Half.sign, L]
  · apply G.stamp_mono hi
    · constructor <;> norm_num [Half.sign, L]
    · constructor <;> norm_num [Half.sign, L]
    · norm_num [Half.sign, L]

lemma seams (hi : W.has i) (hl : l ∈ W.labels i) :
    W.seam i .back < W.clock i l.1 ∧ W.clock i l.1 < W.seam i .out :=
  ⟨(G.seam_cuts hi).1.trans (G.cuts hi hl).1, (G.cuts hi hl).2.trans (G.seam_cuts hi).2⟩

lemma seam_zoom (hi : W.has i) (s) : |W.zoomTime i (W.seam i s)| < 3 * L := by
  unfold seam
  have hb : |s.sign * (2 * L)| = 2 * L := by
    rw [abs_mul, s.abs_sign, abs_of_pos (show 0 < 2 * L from by norm_num [L]), one_mul]
  have he := G.stamp_err hi (s := s.sign * (2 * L)) (by rw [hb]; norm_num [L])
  have hs := abs_sub_abs_le_abs_sub (W.zoomTime i (W.stamp i (s.sign * (2 * L)))) (s.sign * (2 * L))
  rw [hb] at he hs
  linarith only [hs, he, L_pos]

lemma seam_in_slot (hi : W.has i) (s) :
    i.age (W.seam i s) ∈ Ioo 0.11 (Real.log 2 - 0.11) :=
  G.time_slot hi _ ((G.seam_zoom hi _).le.trans (by norm_num [L]))

end Foot

lemma sleeve_kick : (0.136 : ℝ) ∈ sleeve := sleeve_mem (by norm_num) (by norm_num)

namespace Rays
variable (G : W.Rays) {r : ℝ}
include G

lemma reach_seam (hi : W.has i) (hl : l ∈ W.labels i) (hr : r ∈ sleeve) :
    W.reach i.origin i l r < W.seam i .back := by
  apply (G.reach_early hi hl hr).trans
  have hb := abs_lt.mp (G.seam_zoom hi .back)
  apply (G.zoomTime_mono hi).lt_iff_lt.mp
  rw [G.zoom_blowTime hi]
  exact lt_trans (by norm_num [L]) hb.1

lemma start_clock (hi : W.has i) (hl : l ∈ W.labels i) :
    W.start i.origin i l < W.clock i l.1 :=
  (G.reach_seam hi hl sleeve_top).trans (G.seams hi hl).1

lemma start_kick (b) (hi : W.has i) (hl : l ∈ W.labels i) :
    W.start b i l < W.kick b i :=
  (G.kick_window b hi hl (by rw [sub_self, abs_zero]; exact (G.span_pos hi).le)).1

lemma kick_lt (b) (hi : W.has i) (hl : l ∈ W.labels i) :
    W.kick b i < W.reach b i l 0.136 :=
  (G.kick_window b hi hl (by rw [sub_self, abs_zero]; exact (G.span_pos hi).le)).2

lemma kick_seam (hi : W.has i) : W.kick i.origin i < W.seam i .back :=
  (G.kick_lt _ hi (W.zero_label i)).trans (G.reach_seam hi (W.zero_label i) sleeve_kick)

lemma kick_rad (b) (hi : W.has i) (hl : l ∈ W.labels i) :
    rad (sp (W.place b i l (W.kick b i))) ∈ Ioo 0.136 0.138 :=
  ⟨(G.lt_reach hi hl sleeve_kick (G.start_kick b hi hl).le).mp (G.kick_lt b hi hl),
    G.place_mem hi hl (G.start_kick b hi hl)⟩

lemma kick_pass (b) (hi : W.has i) (hl : l ∈ W.labels i) :
    W.Pass b i l (W.kick b i) :=
  ⟨hi, hl, G.start_kick b hi hl, by
    rintro rfl
    exact ((G.kick_seam hi).trans (G.seams hi hl).1).ne⟩

lemma reach_pass (b) (hi : W.has i) (hl : l ∈ W.labels i) (hr : r ∈ sleeve) (hr' : r < 0.138) :
    W.Pass b i l (W.reach b i l r) :=
  ⟨hi, hl, G.reach_anti b hi hl hr sleeve_top hr', by
    rintro rfl
    exact ((G.reach_seam hi hl hr).trans (G.seams hi hl).1).ne⟩

lemma on_reach (hx : W.On b i l x) (hr : r ∈ sleeve) :
    (x 0 < W.reach b i l r ↔ r < rad (sp x)) ∧
      (W.reach b i l r < x 0 ↔ rad (sp x) < r) := by
  rw [G.lt_reach hx.has hx.small hr hx.after.le, G.reach_lt hx.has hx.small hr hx.after.le, hx.eq]
  exact ⟨Iff.rfl, Iff.rfl⟩

end Rays

namespace Optics
variable (G : W.Optics)
include G

lemma inv_eq (hx : W.On b i l x) : W.inv b x = l.pack (x 0) := by
  rw [inv, G.label_eq hx]

lemma jac_det_ne (hx : W.On b i l x) : (jacmat (W.map b i) (W.inv b x)).det ≠ 0 := by
  rw [G.inv_eq hx]
  exact G.jac_ne hx.has (size_le hx.small) hx.after hx.off

lemma on_overlap (hx : W.On b i l x) :
    putAt b x ∈ putAt (!b) '' field ↔ x 0 < W.reach b i l (Flight.invR 0.138) := by
  rw [G.overlap_iff (G.lanes_field _ hx.lanes)]
  exact (G.on_reach hx (r := Flight.invR 0.138) ⟨le_rfl, sleeve_top.1⟩).1.symm

lemma sleeve_age_lt {H} (h : W.Covers i H) (hx : W.On b i l x)
    (hr : Flight.invR 0.138 ≤ rad (sp x)) : i.age (x 0) < H := by
  have hm : Flight.invR 0.138 ∈ sleeve := ⟨le_rfl, sleeve_top.1⟩
  refine lt_of_le_of_lt ?_ (h.sleeve_age b l (size_le hx.small) _ hm)
  exact sub_le_sub_right (le_of_not_gt fun h => hr.not_gt ((G.on_reach hx hm).2.mp h)) _

lemma overlap_age_lt {H} (h : W.Covers i H) (hx : W.On b i l x)
    (hy : putAt b x ∈ putAt (!b) '' field) : i.age (x 0) < H :=
  G.sleeve_age_lt h hx ((G.overlap_iff (G.lanes_field _ hx.lanes)).mp hy).le

lemma on_field (hx : W.On b i l x) : x ∈ field := G.lanes_field _ hx.lanes

lemma emission_on (hx : W.On i.origin i l x) (hout : W.clock i l.1 < x 0) (Z) :
    W.emission i Z x =
      (W.flux i.origin x * Z l) • Reduced.emit (W.base i.origin x) (W.k i.origin x) := by
  unfold emission
  dsimp only
  rw [G.label_eq hx, ite_eq_left ⟨hx, hout⟩]

end Optics

lemma emission_off (hx : ∀ l, W.On i.origin i l x → ¬ W.clock i l.1 < x 0) (Z) :
    W.emission i Z x = 0 := by
  unfold emission
  dsimp only
  exact ite_eq_right fun h => hx _ h.1 h.2

namespace Patches
variable (G : W.Patches)
include G

lemma hole_tile (hi : W.has i) : W.hole i ⊆ W.tile i :=
  (W.hole_diamond i).trans (G.diamond_tile hi eight_le)

lemma tile_exterior (hi : W.has i) (hx : x ∈ W.tile i) :
    x ∈ W.exterior i.origin ↔ x ∉ W.hole i := by
  refine ⟨fun h => h.2 i hi rfl, fun hn => ⟨G.tile_field hi hx, ?_⟩⟩
  intro j hj he hx'
  have e := G.tile_unique hi hj he hx (G.hole_tile hj hx')
  exact hn (e.symm ▸ hx')

lemma home_exterior (hx : W.On i.origin i l x) :
    x ∈ W.exterior i.origin ↔ x ∉ W.hole i := by
  refine ⟨fun h => h.2 i hx.has rfl, fun hn => ⟨G.on_field hx, ?_⟩⟩
  intro j hj he hx'
  have e := G.tile_own hj he (G.hole_tile hj hx') hx
  exact hn (e ▸ hx')

lemma inlet_overlap (hi : W.has i) (p) {T} (hT : T ≤ maxT) (x) :
    W.zoom i x ∈ (W.inlet i p).overlap T ↔
      x ∈ W.diamond i T ∧ x ∈ W.exterior i.origin := by
  rw [Inlet.overlap, Set.mem_sdiff, G.inlet_diamond hi p hT, G.inlet_hole hi]
  exact and_congr_right fun hx => (G.tile_exterior hi (G.diamond_tile hi hT hx)).symm

lemma inlet_on' (hi : W.has i) (p s l₀) (hx : x ∈ W.diamond i maxT) :
    let l := W.relabel i l₀
    (W.inlet i p).On s l₀ (W.zoom i x) ↔ W.On i.origin i l x ∧ W.leg i.origin i l (x 0) = s := by
  dsimp only
  rw [← G.inlet_on hi p s _ hx, G.zoomLabel_relabel hi]

lemma diamond_seam_point (hi : W.has i) (hl : l ∈ W.labels i) (s) :
    let x := W.place i.origin i l (W.seam i s)
    W.On i.origin i l x ∧ W.leg i.origin i l (x 0) = s ∧
      x ∈ W.diamond i (8 * L) ∧ x ∈ W.exterior i.origin :=
  let h := G.seam_stretch hi hl s
  ⟨h.1.1.on, h.1.2, G.seam_diamond hi hl s, h.2⟩

lemma back_stretch (hi : W.has i) (hl : l ∈ W.labels i) (ht : W.start i.origin i l < t)
    (hs : t ≤ W.seam i .back) : t ∈ W.stretch i.origin i l .back := by
  have hc := hs.trans_lt (G.seams hi hl).1
  have hp : W.Pass i.origin i l t := ⟨hi, hl, ht, fun _ => hc.ne⟩
  have he : W.leg i.origin i l t = .back :=
    (W.leg_back ..).mpr (by rw [W.home_out]; exact hc.not_gt)
  refine ⟨⟨hp, he⟩, (G.cut_iff hp.on).mpr ?_⟩
  rw [W.place_time, he]
  simpa [Half.sign] using hs.trans_lt (G.seam_cuts hi).1

lemma out_stretch (hi : W.has i) (hl : l ∈ W.labels i) (hs : W.seam i .out ≤ t) :
    t ∈ W.stretch i.origin i l .out := by
  have hc := (G.seams hi hl).2.trans_le hs
  have hp : W.Pass i.origin i l t :=
    ⟨hi, hl, (G.start_clock hi hl).trans hc, fun _ => hc.ne'⟩
  have he : W.leg i.origin i l t = .out := (W.leg_out ..).mpr ⟨rfl, hc⟩
  refine ⟨⟨hp, he⟩, (G.cut_iff hp.on).mpr ?_⟩
  rw [W.place_time, he]
  simpa [Half.sign] using (G.seam_cuts hi).2.trans_le hs

lemma away_stretch (hi : W.has i) (hl : l ∈ W.labels i) (hb : b ≠ i.origin)
    (ht : W.start b i l < t) : t ∈ W.stretch b i l .back :=
  let hp : W.Pass b i l t := ⟨hi, hl, ht, fun he => (hb he).elim⟩
  ⟨⟨hp, (W.leg_back ..).mpr fun h => hb h.1⟩, G.away_exterior hp.on hb⟩

lemma kick_stretch (b) (hi : W.has i) (hl : l ∈ W.labels i) :
    W.kick b i ∈ W.stretch b i l .back := by
  by_cases hb : b = i.origin
  · subst b
    exact G.back_stretch hi hl (G.start_kick _ hi hl) (G.kick_seam hi).le
  · exact G.away_stretch hi hl hb (G.start_kick _ hi hl)

end Patches

lemma Stitch.mono {V H H'} (h : W.Stitch V i H) (hh : H' ≤ H) : W.Stitch V i H' :=
  { h with germ := fun _ hx => h.germ _ (W.range_mono i hh hx) }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way
