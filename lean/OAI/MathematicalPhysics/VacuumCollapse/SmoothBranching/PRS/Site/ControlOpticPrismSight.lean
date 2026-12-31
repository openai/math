module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPlot

/-!
# Following an aperture through the chambers

This file records the geometry of aperture cutoffs in global Cartesian
variables. The useful fact is that the windows for sufficiently large age
cutoffs are *exactly* the chamber windows when restricted to a chamber.
Age is not canonical on an overlap, but it is always short there.
This is also why we can use the simple cutoffs of `carrier`, which agree on
overlaps.

See also `Prism.Vision` (application to any theater in our hypotheses).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Cyl WJ EAlg Control
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

theorem window_mono (s : Site) {d d' : ℝ} {age age' : UnitID → ℝ} (hd : d ≤ d')
    (ha : ∀ i, s.has i → age i ≤ age' i) : s.window d age ⊆ s.window d' age' := by
  rintro x ⟨hx, b, y, i, l, hy, he, hl, ht⟩
  exact ⟨hx, b, y, i, l, hy, he, hl.trans_le hd, ht.trans_le (ha i hy.has)⟩

theorem beam_mono (s : Site) {d d' : ℝ} (hd : d ≤ d') : s.beam d ⊆ s.beam d' :=
  s.window_mono hd (fun _ _ => le_rfl)

/-- Geometry package. For the included whole-cylinder facts see
`Plotted`. -/
structure Sighted (s : Site) : Prop extends s.Plotted where
  age_high {i} (hi : s.has i) : 2 ≤ s.H i
  open_window (d age) : IsOpen (s.window d age)
  window_iff {d age} (ha : ∀ i, s.has i → s.H i ≤ age i) {b y} (hy : y ∈ Way.field) :
    putAt b y ∈ s.window d age ↔
      putAt b y ∈ s.exterior ∧
      ∃ i l, s.way.On b i l y ∧ s.way.size i l < d ∧ i.age (y 0) < age i
  dy_window {d} (f : ℝ → ℝ) {k : ℤ} {x} :
    dy (k * s.ticks) x ∈ s.window d (f ∘ s.H) ↔ x ∈ s.window d (f ∘ s.H)
  brim_exterior (c : Optic.Cue) : c.brim ⊆ s.exterior
  carrier_cd {x} (hx : x ∈ s.exterior) : ContDiffAt ℝ ∞ s.carrier x
  carrier_echo {k : ℤ} {x} (hx : x ∈ s.exterior) :
    s.carrier (dy (k * s.ticks) x) = s.carrier x
  carrier_eq {b y} (hy : y ∈ Way.field) (hx : putAt b y ∈ s.surround) :
    s.carrier ∘ putAt b =ᶠ[𝓝 y] s.way.phase b
  carrier_grad {b y} (hy : y ∈ Way.field) (hx : putAt b y ∈ s.surround)
      {i l} (he : s.way.On b i l y) :
    grad (s.carrier ∘ putAt b) y = (s.way.ζ i)⁻¹ • s.way.k b y
  null {b y} (hy : y ∈ Way.field) (hx : putAt b y ∈ s.surround) :
    symb (Reduced.psym (s.mint.base b y)) (grad (s.carrier ∘ putAt b) y) = 0

namespace Sighted

variable {s : Site} (h : s.Sighted) {d : ℝ} {k : ℤ} {x : V 4}
include h

theorem young_aperture : s.young ⊆ s.aperture :=
  s.window_mono le_rfl fun _ hi => by linarith only [h.age_high hi]

theorem beam_aperture (hd : d ≤ 10) : s.beam d ⊆ s.aperture :=
  s.window_mono hd fun _ hi => by linarith only [h.age_high hi]

theorem aperture_surround : s.aperture ⊆ s.surround :=
  s.window_mono (by norm_num) fun _ hi => by linarith only [h.age_high hi]

theorem open_young : IsOpen s.young := h.open_window ..

theorem young_iff {b y} (hy : y ∈ Way.field) :
    putAt b y ∈ s.young ↔ putAt b y ∈ s.exterior ∧
    ∃ i l, s.way.On b i l y ∧ s.way.size i l < 10 ∧ i.age (y 0) < s.H i :=
  h.window_iff (fun _ _ => le_rfl) hy

theorem open_aperture : IsOpen s.aperture := h.open_window ..

theorem aperture_iff {b y} (hy : y ∈ Way.field) :
    putAt b y ∈ s.aperture ↔ putAt b y ∈ s.exterior ∧
    ∃ i l, s.way.On b i l y ∧ s.way.size i l < 10 ∧ i.age (y 0) < 2 * s.H i + 2 :=
  h.window_iff (fun _ hi => by linarith only [h.age_high hi]) hy

theorem open_surround : IsOpen s.surround := h.open_window ..

theorem surround_iff {b y} (hy : y ∈ Way.field) :
    putAt b y ∈ s.surround ↔ putAt b y ∈ s.exterior ∧
    ∃ i l, s.way.On b i l y ∧ s.way.size i l < 12 ∧ i.age (y 0) < 3 * s.H i :=
  h.window_iff (fun _ hi => by linarith only [h.age_high hi]) hy

theorem open_beam (d : ℝ) : IsOpen (s.beam d) := h.open_window ..

theorem beam_iff {b y} (hy : y ∈ Way.field) :
    putAt b y ∈ s.beam d ↔ putAt b y ∈ s.exterior ∧
    ∃ i l, s.way.On b i l y ∧ s.way.size i l < d ∧ i.age (y 0) < 1.5 * s.H i :=
  h.window_iff (fun _ hi => by linarith only [h.age_high hi]) hy

theorem dy_young : dy (k * s.ticks) x ∈ s.young ↔ x ∈ s.young :=
  h.dy_window id

theorem dy_aperture : dy (k * s.ticks) x ∈ s.aperture ↔ x ∈ s.aperture :=
  h.dy_window (fun t => 2 * t + 2)

theorem dy_surround : dy (k * s.ticks) x ∈ s.surround ↔ x ∈ s.surround :=
  h.dy_window (fun t => 3 * t)

theorem dy_beam : dy (k * s.ticks) x ∈ s.beam d ↔ x ∈ s.beam d :=
  h.dy_window (fun t => 1.5 * t)

end Sighted

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site
