module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint.Shop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterLobby
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkBuilt

/-!
# Licensing a shop

To use a physical pen in the ordinary dictionary, we ask for
geometry and rate licenses and for the specified printing recipes
to be in use (one mill in all cases). The actual certification of
effective responses is separate.

Also, some geometry lemmas at the working area; and the link
between glyph readings and pose waveforms, including slope sampling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Dict.Mint

open ZoomCalc
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]
variable {y : Year} {ι : Type}

namespace Shop

abbrev key (s : Shop y ι) := y.key s.cell

variable [Pen.Press]

/-- Geometry and recipes, against fixed knobs. -/
structure License (s : Shop y ι) (knobs : ℕ → K) : Prop where
  built (i) : (s.snap i).Built s.key (s.gear i)
  nominal (i) : s.venue i = (s.snap i).nominal
  mill (i) : (s.snap i).mill = Pen.Print.build y.menu knobs
  setting (w) : Pen.Setting (s.width w) (knobs w)
  constant : Price 0 s.Λ

/-- Shop licensed. -/
def Licensed (s : Shop y ι) : Prop := ∃ knobs, s.License knobs

variable {s : Shop y ι}

theorem licensed_leaflet {l : Leaflet K} (h : l.Good y)
    (built : ∀ i, (s.snap i).Built s.key (s.gear i))
    (nominal : ∀ i, s.venue i = (s.snap i).nominal)
    (mill : ∀ i, (s.snap i).mill = l.mill y.menu s.cell)
    (constant : Price 0 s.Λ) : s.Licensed :=
  ⟨_, built, nominal, mill, fun w => ⟨h.knob _ w, h.knob_pos _ w⟩, constant⟩

omit [Pen.Press] in
theorem wages_leaflet {l : Leaflet K} (h : l.Good y)
    (drum : ∀ i, s.drum i = l.drum y.menu s.cell)
    (price : ∀ kind, s.Open kind → s.p kind = y.batchFare s.cell (s.ticket kind)) :
    s.Wages := by
  intro kind ho a ha j neg _ _
  rw [price kind ho, ← ha.1]
  refine ⟨_, h.drum _ _ a false j neg, fun i => ?_⟩
  rw [drum]
  rfl

end Shop
end Dict.Mint
end

/-! ## Geometry for licensed sleeves -/

open DSL Stave ZoomCalc
variable [Zoom]

/-- Useful warp properties at a given snapshot. -/
structure Wing.Shaped (r : Gear) (w : Wing K) : Prop where
  richWarp : Warp.Rich r.b r.cost w.chart w.warp
  stretch : UniformZ r.b w.warp.stretch
  gSlope : UniformZ r.b w.warp.gSlope
  maps_bend {p} : 0 ≤ p → ∀ a, Set.MapsTo w.warp.bend (disc (p+r.b) a) (disc p (w.warp.bend a))
  maps_unbend {p} : 0 ≤ p → ∀ a, Set.MapsTo w.warp.unbend
    (disc (p+r.b) a) (disc p (w.warp.unbend a))

theorem Pen.Snap.Built.shaped [DSL.ChartTheory] {s : Pen.Staff} {p : Pen.Snap s K}
    {k : Pen.Key} {r} (h : p.Built k r) (e) : (p.wing e).Shaped r := by
  have hr := h.valid
  obtain ⟨ρ, _, _, _, _, v, h, rfl⟩ := h
  have h := ((h.good.stave.wing e).warp.warpVision
    (hr.cost_nonneg.trans hr.cost_le) hr.cost_nonneg)
  have pair {r : ℝ} {a b : Coord K} (ha : a ∈ disc r b) : (v,a) ∈ disc r (v,b) := by
    rw [disc_prod]; exact ⟨by simp, ha⟩
  have pull {f : (ρ → K) × Coord K → K} (hf : UniformZ r.b f) :
      UniformZ r.b (fun a => f (v,a)) :=
    ⟨hf.lifts.comp (.pair (.const v) .id) (Set.mapsTo_univ ..),
      fun _ => (hf.hol _).comp (.pair (.const v) .id) fun _ => pair⟩
  refine ⟨h.rich v, pull h.stretch, pull h.gSlope, ?_, ?_⟩
  · intro _ hp a _ hb
    have hn := h.maps_bend hp _ (pair hb)
    rw [disc_prod] at hn; exact hn.2
  · intro _ hp a _ hb
    have hn := h.maps_unbend hp _ (pair hb)
    rw [disc_prod] at hn; exact hn.2

namespace Dict.Mint

open SlotAperture
variable {s : Pen.Staff} {ι : Type}

namespace Sleeve

/-- Partial license: geometry and shade. -/
structure Licensed (k : Pen.Key) (u : Sleeve s ι) : Prop where
  built (i) : (u.snap i).Built k (u.gear i)
  shade : u.ShadeSound (k.w 2)

/-- Dim to zero off the working area. -/
def dim (u : Sleeve s ι) (f : View ι) : View ι := by
  classical
  exact fun r t => if u.V r t then f r t else 0

variable {u : Sleeve s ι} {k : Pen.Key} {f : View ι} {r : Ray ι} {t : K}

theorem V.dim (h : u.V r t) (f) : u.dim f r t = f r t :=
  ite_eq_left h

theorem dim_zero (h : ¬ u.V r t) (f) : u.dim f r t = 0 :=
  ite_eq_right h

theorem dim_ne (h : u.dim f r t ≠ 0) : u.V r t :=
  of_not_not fun hn => h (dim_zero hn f)

theorem Terrain.dim {b : ℝ} {P : View ι → Prop} (hp : u.Terrain b P) (hf : P f) :
    P (u.dim f) :=
  hp.congr hf fun _ _ ht => (ht.dim f).symm

theorem Paid.dim {p : ℝ} (hf : u.Paid p f) (r t) : Price p (u.dim f r t) := by
  by_cases ht : u.V r t
  · rw [ht.dim]; exact hf ht
  · rw [dim_zero ht]; exact .zero

theorem Guarded.dim (hg : u.Guarded f) (hc : u.canvas r t < 0.22) : u.dim f r t = 0 := by
  by_cases ht : u.V r t
  · rw [ht.dim]; exact hg ht hc
  · exact dim_zero ht f

theorem V.of_canvas (h : u.shade r) (g : 0.17 ≤ u.canvas r t) : u.V r t :=
  ⟨h, .of_le g⟩

theorem V.canvas_pos (h : u.V r t) : 0 < u.canvas r t :=
  h.2.pos (.milli (by norm_num))

namespace Licensed
variable (hu : u.Licensed k)
include hu

theorem legal (i) : (u.wing i).Legal (u.gear i) (u.snap i).nom :=
  (hu.built i).legal.wing _

theorem b_le (i) : (u.gear i).b ≤ k.w 2 :=
  (hu.built i).aligned.entry.trans (k.mono (by decide))

theorem light (h : u.V r t) : (u.wing r.i).chart.light (r.l,t) = 1 :=
  (hu.legal _).aperture.light h.canvas_pos

theorem lit (h : u.V r t) : (u.wing r.i).Lit (r.l,t) :=
  ⟨1, one_pos, by rw [hu.light h, map_one]⟩

theorem offset (h : u.shade r) : |(u.snap r.i).stave.offset r.z| ≤ 0.10 := by
  have hs := (hu.built r.i).legal
  have hp := hs.valid.port_pos
  have hp' := hs.valid.port_le
  rw [Stave.offset, hs.tiled, hs.port]
  split
  · rename_i ht
    have hb := hu.shade.band h
    rw [Gear.band, ite_eq_left ht] at hb
    obtain ⟨d, hd, lo, hi⟩ := hb
    rw [cfrac_eq' (y := r.z - (u.gear r.i).port / 2 - d)
        (abs_lt.mpr ⟨by linarith only [hp', lo], by linarith only [hp', hi]⟩)
        (by simpa only [sub_sub_cancel] using hd),
      abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
    exact ⟨by linarith only [hp, lo], by linarith only [hp, hi]⟩
  · norm_num

theorem glow (h : u.shade r) :
    (u.snap r.i).stave.glow (u.e r.i) r.z r.l = 1 :=
  Stave.glow_eq_one (le_trans (by norm_num) (hu.shade.shine h)) (hu.offset h)

theorem open_shade (h : u.shade r) : (u.snap r.i).stave.Open (u.e r.i) r.z r.l :=
  Stave.open_of_glow (by rw [hu.glow h]; exact one_ne_zero)

theorem face (h : u.shade r) (g : ShadeLE 0.2 (u.canvas r t)) :
    (u.snap r.i).stave.Face (u.e r.i) r.z (r.l,t) :=
  ⟨hu.open_shade h, g⟩

theorem shaped [ChartTheory] (i) : (u.wing i).Shaped (u.gear i) :=
  (hu.built i).shaped _

theorem band (h : u.shade r) : r.z ∈ (u.gear r.i).band (-1) 1 := by
  have hp := (hu.built r.i).valid.port_pos
  have hz := hu.shade.band h
  rw [Gear.band] at hz ⊢
  split at hz <;> rename_i g
  · obtain ⟨y,hy,lo,hi⟩ := hz
    rw [ite_eq_left g]
    exact ⟨_,hy,by linarith,by linarith⟩
  · rw [ite_eq_right g]; trivial

variable [Stave.Theory]

theorem rich (i) : (u.wing i).Rich (u.gear i) (u.snap i).nom :=
  (hu.built i).pen _

theorem posed (h : u.V r t) :
    (u.wing r.i).Posed (u.gear r.i) (u.snap r.i).nom r.z (r.l,t) :=
  (hu.rich _).posed (hu.band h.1) (hu.lit h)

theorem dim_lifts (hf : u.Wide (k.w 2) f) (hg : u.Guarded f) (r) :
    Lifts (u.dim f r) := by
  by_cases hr : u.shade r
  · have hc : Lifts (u.canvas r) := ((hu.rich _).smooth.canvas.lifts).comp
      (.pair (.const r.l) .id) (Set.mapsTo_univ ..)
    refine LiftsOn.glue₂ (.lt (.const 0.17) hc) (.lt hc (.const 0.22))
      ?_ ?_ ?_
    · intro t _
      rcases lt_or_ge 0.17 (u.canvas r t) with h | h
      · exact .inl h
      · exact .inr (h.trans_lt (by norm_num))
    · refine ((hf.line_lifts r).mono
        (fun _ ht => V.of_canvas hr (le_of_lt ht.2))).congr ?_
      intro t ht; exact ((V.of_canvas hr ht.2.le).dim f).symm
    · exact (LiftsOn.const 0).congr fun _ ht => (hg.dim ht.2).symm
  · exact (LiftsOn.const 0).congr fun _ _ =>
      (dim_zero (fun ht => hr ht.1) f).symm

variable [ArcTheory]

theorem canvas_small {i} {a a'} (h : a' ∈ disc (k.w 2) a) :
    High 0 ((u.wing i).canvas a' - (u.wing i).canvas a) := by
  refine ((hu.rich i).smooth.canvas.hol a).mapsTo_disc ?_
    (High.mono h (hu.b_le i))
  intro x _
  have hc := (hu.legal i).aperture.canvas x
  exact Price.one.of_le hc.1 hc.2

theorem through {i p} (hp : p ∈ u.patch i) : disc (k.w 2) p ⊆ u.patch i := by
  intro q hq
  rw [disc_prod] at hq
  have hc : q.2.1 ∈ disc (k.w 2) p.2.1 := by
    have := hq.2; rw [disc_prod] at this; exact this.1
  exact ⟨hu.shade.near hp.1 hq.1 hc, hp.2.of_high_right (hu.canvas_small hq.2)⟩

theorem dim_hol (hf : u.Wide (k.w 2) f) (i p) :
    Hol (slice (u.dim f) i) (disc (k.w 2) p) := by
  by_cases hp : p ∈ u.patch i
  · exact (hf.hol hp).congr fun _ hq => (V.dim (hu.through hp hq) _).symm
  · refine (Hol.const 0).congr fun q hq => (dim_zero (fun h => hp (hu.through h ?_)) _).symm
    exact High.sub_symm hq

theorem dim_line (hf : u.Wide (k.w 2) f) (hg : u.Guarded f) (r) :
    UniformZ (k.w 2) (u.dim f r) :=
  ⟨hu.dim_lifts hf hg r, fun t =>
    (hu.dim_hol hf r.i (r.z,r.l,t)).comp
      (.pair (.const r.z) (.pair (.const r.l) .id))
      (by intro x hx; rw [disc_prod, disc_prod]; exact ⟨by simp, by simp, hx⟩)⟩

end Licensed

namespace Hired

variable [Stave.Theory]
variable (hu : u.Licensed k) {i : ι} {ink}
    (hi : u.Hired i f ink)
include hu hi

/-- On any lit patch, even if not shaded or having low canvas,
the central reading gives the dimmed program exactly. -/
theorem dim (z) {a : Coord K} (ha : (u.wing i).Lit a) :
    ink (u.e i) (z, (u.wing i).chart.pos a) = u.dim f ⟨i,z,a.1⟩ a.2 := by
  by_cases h : u.V ⟨i,z,a.1⟩ a.2
  · rw [h.dim]; exact hi.here h
  rw [dim_zero h]
  by_contra hn
  obtain ⟨_,l,t,ht,hx⟩ := hi.support hn
  have hb := hu.lit ht
  have hm : (u.wing i).Mate (l,t) a :=
    ⟨hb, ha, Bright.pos hb, Bright.pos ha, hx.symm⟩
  apply h
  refine ⟨hu.shade.deck ht.1 hm, ?_⟩
  change ShadeLE _ ((u.wing i).canvas a)
  rw [← ((hu.rich i).twins hm).canvas]
  exact ht.2

variable [DSL.ChartTheory] [Pen.SpotTheory]

/-- With the glyph's flare, at all spots. -/
theorem record (j) (q) :
    let g := (u.snap i).record (u.e i) j q
    (g.flare : KC) * ink (u.e i) g.take =
      slice (u.dim f) i ((u.snap i).sample (u.e i) j q) := by
  intro g
  let p := (u.snap i).sample (u.e i) j q
  change (g.flare : KC) * ink (u.e i) (p.1,(u.wing i).chart.pos p.2) =
    u.dim f ⟨i,p.1,p.2.1⟩ p.2.2
  by_cases h : u.V ⟨i,p.1,p.2.1⟩ p.2.2
  · have light : (u.wing i).chart.light p.2 = 1 := hu.light h
    have hf : g.flare = 1 := by
      change (DSL.flare 1 ((u.wing i).chart.light p.2)).re = 1
      rw [light, DSL.flare_one (by norm_num)]
      simp
    rw [hf, hi.dim hu p.1 (hu.lit h)]
    simp
  by_cases hn : g.flare = 0
  · rw [hn, dim_zero h]; simp
  have hl : (u.wing i).Lit p.2 :=
    ((hu.built i).spotAPI.badge (u.e i) j q).lit hn
  rw [hi.dim hu p.1 hl, dim_zero h, mul_zero]

/-- A transaction's actual glyph reading and its approximation
along the affine coordinate of the spot's own launch, at the
slope of the badge. -/
theorem sample [ArcTheory] (hf : u.Wide (k.w 2) f) (hp : u.Paid (-k.w 1700) f)
    {j} (hj : s.solo j = false) {q : Pen.Spot} (ha : (u.wing i).Lit q.a) :
    let g := (u.snap i).record (u.e i) j q
    let b := (u.snap i).badge (u.e i) j q
    Price (k.w 44000) ((g.flare : KC) * ink (u.e i) g.take -
      u.dim f ⟨i, q.z, q.l⟩ ((u.wing i).warp.aff (q.l,b.v))) := by
  intro g b
  unfold g
  rw [hi.record hu, Pen.Snap.sample, hj, ite_eq_right (by decide)]
  let p := (q.z, (u.wing i).warp.unbend (q.l,b.v))
  let p' := (b.z0, (u.wing i).warp.unbend (b.l0,b.v0))
  change Price _ (slice (u.dim f) i p' - slice (u.dim f) i p)
  have t : k.w 2 ≤ k.w 44000 := k.mono (by decide)
  have h₁ := k.gap 44000 44999 (by decide) (by decide)
  have h₂ := k.pos 44000
  have h₃ := hu.b_le i
  have hd : p' ∈ disc (4*k.w 44000) p := by
    have hb := (hu.built i).spotAPI.payment (e := u.e i) (q := q) ha j
    have hv := ((hu.built i).spotAPI.badge (u.e i) j q).v0_sub.mono
      (k.mono (by decide : 44999 ≤ 100000))
    have hs : 4 * k.w 44000 + (u.gear i).b < k.w 44999 := by linarith
    rw [disc_prod]
    refine ⟨hb.z0_sub.high (by linarith), (hu.shaped i).maps_unbend
      (by linarith : 0 ≤ 4 * k.w 44000) (q.l,b.v) (show (b.l0,b.v0) ∈ _ from ?_)⟩
    rw [disc_prod]
    exact ⟨hb.l0_sub.high hs, hv.high hs⟩
  have le : k.w 2 ≤ 4 * k.w 44000 := by linarith
  have le' : k.w 1700 ≤ k.w 44000 := k.mono (by decide)
  exact ((hu.dim_hol hf i p).high_sub_disc
    (fun _ _ => hp.dim _ _) (High.mono hd le) (by simp) hd).price.mono (by linarith)

end Hired
end Sleeve

theorem Shop.License.sleeve [Request] [Design] [Forecast] [Pen.Press]
    {y : Year} {u : Shop y ι} {knobs} (h : u.License knobs) (hs : u.Setup) :
    u.toSleeve.Licensed u.key :=
  ⟨h.built, hs.shade⟩

end Dict.Mint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
