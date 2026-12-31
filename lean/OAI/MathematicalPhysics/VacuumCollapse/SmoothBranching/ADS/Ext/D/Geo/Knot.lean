module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Skein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsPulse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Ride
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Through a coil placement

Rules for the short-chord geometry in ADS dann.

* Pointwise calculations, including after changing observer by
  translation and rotation (`Breeze`) and using still another
  representative in the pocket chart. We keep track of the turns
  when needed.
* Widths and prices at broad and short scales. `Sector`, `Site`,
  `Stroke`, `Line` and two estimates `Broad`, `ShortScale`. We get rid of
  time and longitude restrictions here.
* Illumination and other markers on such tests; see in particular
  `propagate`, for sectors with ordinary taper cost. The angular and
  depth precisions here are just from the short scales, not trying
  to pay for the guard transitions. To go through the guard, we
  pay a little extra (`Taut`); through a possibly finer depth taper,
  we need a test of depth (`Sharp`).
* Tethering to a sector, even as we move on a whole plot.
  We use this for the probe velocity tests (`Walk`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealArith

section

open ZoomCalc DSL T.Glide Rotate Spring
open scoped Matrix

variable [Zoom]

namespace Knot
variable {c : Coil} {y : K} {a : Coord K} {u : K4}

open Filter

/-- A sector is stable as a germ, and so the placement
prescriptions can be used even for differentials. -/
theorem eventually_wavy {p : Pattern} (ha : p.wavy y a) :
    ∀ᶠ a' in nhdsZ a, p.wavy y a' := by
  filter_upwards [disc_mem_nhdsZ (max (2 * p.fee) p.fee)] with b hb
  change High _ (b - a) at hb
  constructor
  · unfold Pattern.pure
    rw [← sub_add_sub_cancel (b.1 2) (a.1 2)]
    exact (hb.fst.apply 2 |>.price.mono (le_max_left ..)).add ha.1
  · rw [← sub_add_cancel b.2 a.2]
    exact (hb.snd.price.mono (le_max_right ..)).add ha.2

/-- Factor for signed axes. -/
def sign (c : Coil) : K := if c.rev then -1 else 1

/-- Placement matrix. -/
def mirror (c : Coil) : Mat K :=
  Matrix.diagonal ![sign c, sign c, 1, sign c]

theorem sign_mul_sign (c : Coil) : sign c * sign c = 1 := by
  unfold sign
  split <;> norm_num

theorem mirror_mulVec (c : Coil) (x : K4) : mirror c *ᵥ x = c.place x := by
  ext i
  rw [mirror, Matrix.mulVec_diagonal]
  unfold Coil.place sign
  split <;> fin_cases i <;> simp [T.Glide.flip]

/-- Held wing. Also `Skein.Holds` when starting with a skein. -/
abbrev Held (c : Coil) (w : Wing K) : Prop :=
  ∃ t z, w = Breeze.wing (.az t z) c.wing

theorem held (c : Coil) : Held c c.wing :=
  ⟨0, 0, by rw [Iso.az_zero, Breeze.wing_ident]⟩

abbrev knot (c : Coil) (t z : K) : Wing K :=
  Breeze.wing (wheel c.b t z) c.wing

theorem held_knot (c : Coil) (t z : K) : Held c (knot c t z) := ⟨_, _, rfl⟩

variable {w : Wing K} (h : c.Tuned)

theorem light (hw : Held c w) : w.chart.light = c.wing.chart.light := by
  obtain ⟨_, _, rfl⟩ := hw
  rfl

include h

theorem wavy (hw : Held c w) (ha : 0 < w.chart.light a) : c.Wavy a :=
  h.lit.wavy (light hw ▸ ha)

theorem as_knot (hw : Held c w) : ∃ t z, w = knot c t z := by
  obtain ⟨m, n, rfl⟩ := hw
  obtain ⟨t, z, e⟩ := exists_wheel h.pattern.regular m n
  exact ⟨t, z, by rw [e]⟩

theorem pos (t z) (ha : c.Wavy a) :
    (knot c t z).chart.pos a =
      c.b.pocketChart (slide (-t) (-z) (c.pocket a)) := by
  rw [knot, Breeze.wing_pos, (h.place_at ha).pos,
    wheel_symm, slide_chart h.pattern.regular (h.band ha)]
  rfl

theorem reach (hw : Held c w) (ha : c.Wavy a) :
    ∃ p ∈ c.b.pocketBand, w.chart.pos a = c.b.pocketChart p := by
  obtain ⟨t, z, rfl⟩ := as_knot h hw
  exact ⟨_, (Peer.of_slide ..).mem (h.band ha), pos h t z ha⟩

theorem peer (hw : Held c w) (ha : c.Wavy a)
    (hu : u ∈ c.b.pocketBand) (e : w.chart.pos a = c.b.pocketChart u) :
    Peer c.b u (c.pocket a) := by
  obtain ⟨t, z, rfl⟩ := as_knot h hw
  rw [pos h t z ha, slide_chart h.pattern.regular (h.band ha)] at e
  exact Peer.of_wheel h.pattern.regular hu (h.band ha) e.symm

/-- Differential at the wing/breeze placement, using *any*
pocket lift. -/
theorem difZ_pos [ArcTheory] [StaffTheory]
    (hw : Held c w) (hy : c.Center y) (ha : c.wavy y a)
    (hu : u ∈ c.b.pocketBand) (e : w.chart.pos a = c.b.pocketChart u)
    (d : Coord K) :
    difZ w.chart.pos a d =
      c.b.pocketUnit • (Mer.N c.b u *ᵥ c.place (difZ (c.chord y).pos a d)) := by
  obtain ⟨t, z, rfl⟩ := as_knot h hw
  -- Factor locally through the sector.
  let F (a : Coord K) := slide (-t) (-z) (c.place ((c.chord y).pos a))
  have epos {a} (g : c.wavy y a) :
      (knot c t z).chart.pos a = c.b.pocketChart (F a) := by
    rw [pos h _ _ ⟨y, hy, g⟩, Coil.pocket, (h.place hy g).play]
  have germ : (knot c t z).chart.pos =ᶠ[nhdsZ a] fun a => c.b.pocketChart (F a) :=
    (eventually_wavy ha).mono fun _ => epos
  have bnd : F a ∈ c.b.pocketBand := by
    apply (Peer.of_slide ..).mem
    rw [← (h.place hy ha).play]
    exact h.band ⟨y, hy, ha⟩
  have hpos : HolAt (c.chord y).pos a :=
    ⟨_, (h.safe hy).pos_rate.hol _ (h.pattern.window ha)⟩
  have dF : HasDifZ F a d (c.place (difZ (c.chord y).pos a d)) := by
    simp only [F, ← mirror_mulVec]
    rw [← add_zero (_ *ᵥ difZ ..)]
    exact ((hpos.hasDifZ d).linear (Matrix.toLin' (mirror c))).add (.const _)
  have r := h.pattern.regular
  have hh : HolAt c.b.pocketChart (F a) := ⟨_, (chart r).hol _ bnd⟩
  rw [epos ha] at e
  rw [difZ_congr germ, (hh.hasDifZ_comp dF).difZ, ← jac_mulVec hh,
    ← ((StaffTheory.line r).bars bnd).deck hu e, Mer.N, Matrix.smul_mulVec,
    smul_inv_smul₀ r.pocketUnit_pos.ne']

theorem pos_shift {t z : K} (ha : c.Wavy a)
    (hu : u ∈ c.b.pocketBand) {Y} (hY : Turn (Y / c.b.a))
    (e : c.pocket a = u + ![t, z, 0, Y]) :
    (knot c t z).chart.pos a = c.b.pocketChart u := by
  rw [knot, Breeze.wing_pos, (h.place_at ha).pos, Coil.cart, e,
    shift_chart h.pattern.regular hu _ _ hY]
  simp

end Knot

namespace Skein.Leg
open Knot

/-- Effective legs allow actual transmission,
including with a change of observer. -/
theorem swoop {c : Skein} {x y w} (i : c.Leg x y) (h : c.Spun) (hw : c.Holds w) :
    Swoop w (c.b.pocketChart y) (c.b.pocketChart x) := by
  obtain ⟨t, z, rfl⟩ := as_knot h.toTuned hw
  obtain ⟨Y, hY, g⟩ := i.steps
  obtain ⟨l, s, r, hs, hr, es, er, guard⟩ := g t z
  exact ⟨l, s, r, hs, hr,
    pos_shift h.toTuned (h.lit.wavy hs) i.inner hY es,
    pos_shift h.toTuned (h.lit.wavy hr) i.outer hY er, guard⟩

end Skein.Leg

namespace Knot

/-! ## Sector coordinates -/

structure Sector (c : Coil) (y : K) : Prop where
  tuned : c.Tuned
  center : c.Center y

/-- A site in a sector. -/
structure Site (c : Coil) (y : K) (a : Coord K) : Prop extends Sector c y where
  wavy : c.wavy y a

/-- Movement of site, priced in terms of position
in the pocket chart. Here `Y` means pre-reversal. -/
structure Stroke (c : Coil) (y : K) (a b : Coord K) (v : ℝ) : Prop where
  src : Site c y a
  dst : Site c y b
  depth : High (2 * c.fee + v) (c.depth b - c.depth a)
  angle : High (c.fee + v) (c.Y b - c.Y a)

/-- Sector arc; no analyticity requirement on time and longitude. -/
structure Line (c : Coil) (y : K) (a : K → Coord K) : Prop where
  site : ∀ t ∈ delta, Site c y (a t)
  depth : Arc (c.depth ∘ a)
  angle : Arc (c.Y ∘ a)

variable {c : Coil} {y : K} {a b : Coord K} {u : K4}

namespace Sector

theorem safe (h : Sector c y) :
    (c.chord y).Safe c.toPattern y c.k := h.tuned.safe h.center

theorem valid (h : Sector c y) : c.toPattern.Valid := h.tuned.pattern

theorem back (h : Sector c y) (hu : c.short y u) : Site c y ((c.chord y).back u) :=
  ⟨h, h.safe.wavy hu⟩

theorem play (h : Sector c y) (hu : c.short y u) :
    c.spindle.play ((c.chord y).back u) = u := by
  rw [(h.tuned.place h.center (h.back hu).wavy).play,
    h.safe.pos_back (h.valid.region hu)]

end Sector

namespace Site
variable (h : Site c y a)
include h

theorem wave : c.Wavy a := ⟨_, h.center, h.wavy⟩

theorem place : c.Placement y a := h.tuned.place h.center h.wavy

theorem short : c.short y (c.spindle.play a) := by
  rw [h.place.play]
  exact h.safe.short h.wavy

theorem window : a ∈ c.window y := h.valid.window h.wavy

theorem read : (c.chord y).back (c.spindle.play a) = a := by
  rw [h.place.play, h.safe.back_pos h.window]

omit h in
theorem at_center (k : c.Tuned) (g : c.Wavy a) :
    Site c (c.spindle.center a.1) a := ⟨⟨k, k.pure_center g.isPure⟩, k.wavy_at g⟩

end Site

theorem Line.start {a} (h : Line c y a) : Site c y (a 0) := h.site 0 zero_mem_delta

theorem stroke_any {v} (ha : Site c y a) (hb : Site c y b)
    (ex : c.depth b = c.depth a) (ey : c.Y b = c.Y a) : Stroke c y a b v :=
  ⟨ha, hb, by rw [ex, sub_self]; exact .zero, by rw [ey, sub_self]; exact .zero⟩

theorem Stroke.mono {v w} (h : Stroke c y a b v) (hle : w ≤ v) :
    Stroke c y a b w :=
  ⟨h.src, h.dst, h.depth.mono (by gcongr), h.angle.mono (by gcongr)⟩

theorem Site.near (h : Site c y a)
    (hx : High (2 * c.fee) (u 2 - c.depth a))
    (hy : High c.fee (u 3 - c.Y a)) :
    c.short y u := by
  constructor
  · rw [← sub_add_cancel (u 2) (c.depth a)]
    exact hx.price.add h.short.1
  · rw [← sub_add_sub_cancel (u 3) (c.Y a)]
    exact hy.price.add h.short.2

theorem Site.proceed {v} (h : Site c y a) (hv : 0 ≤ v)
    (hx : High (2 * c.fee + v) (u 2 - c.depth a))
    (hy : High (c.fee + v) (u 3 - c.Y a)) :
    Stroke c y a ((c.chord y).back u) v ∧
      c.spindle.play ((c.chord y).back u) = u := by
  have n := h.near (hx.mono (by rarith [hv])) (hy.mono (by rarith [hv]))
  refine ⟨⟨h, h.back n, ?_, ?_⟩, h.play n⟩
  · unfold Coil.depth
    rwa [h.play n]
  · unfold Coil.Y
    rwa [h.play n]

/-! ## Analyticity across entire broad regions

The chord has disc widths; the slides let us promote these
to the whole window. -/

namespace Sector

variable (h : Sector c y)

private def park (a : Coord K) : Coord K := (pivot (a.1 2), a.2)

private theorem park_arc {a} (ha : Arc a) : Arc (fun t => park (a t)) := by
  refine arc_prod_iff.mpr ⟨arc_pi_iff.mpr fun i => ?_, ha.snd⟩
  fin_cases i
  · exact Arc.const 0
  · exact Arc.const 0
  · exact ha.fst.apply 2

private theorem park_mem {p : Pattern} {v : K} (ha : a.1 ∈ p.labels y)
    (ha' : High p.broad (a.2 - v)) : park a ∈ disc p.broad (pivot y, v) := by
  refine high_prod_iff.mpr ⟨high_pi_iff.mpr fun i => ?_, ha'⟩
  fin_cases i
  · exact High.zero.sub High.zero
  · exact High.zero.sub High.zero
  · exact ha

include h in
private theorem play_arc {a : K → Coord K} (ha : Arc a) :
    ∃ T Z, Arc T ∧ Arc Z ∧ ∀ t, (c.chord y).slide (T t) (Z t) (park (a t)) = a t := by
  let Z t := ((a t).1 1) * (c.chord y).bz⁻¹
  have az := (ha.fst.apply 1).mul (.const (c.chord y).bz⁻¹)
  refine ⟨fun t => (a t).1 0 - (c.chord y).q * Z t, Z,
    (ha.fst.apply 0).sub ((Arc.const _).mul az), az, fun t => ?_⟩
  have bz : 0 < (c.chord y).bz := lt_of_lt_of_le (by norm_num) h.safe.bz.1
  refine Prod.ext ?_ rfl
  simp only [Chord.slide]
  funext i
  fin_cases i <;> simp [Chord.shift, park, pivot, Z]
  rw [mul_left_comm, mul_inv_cancel₀ bz.ne', mul_one]

private theorem pivot_labels {p : Pattern} : pivot y ∈ p.labels y := by
  change High _ (y - y)
  rw [sub_self]
  exact .zero

private theorem pivot_window {p : Pattern} :
    (pivot y, 0) ∈ p.window y := ⟨pivot_labels, .zero⟩

private theorem park_window {p : Pattern} (ha : a ∈ p.window y) :
    park a ∈ disc p.broad (pivot y, 0) := park_mem ha.1 (by rw [sub_zero]; exact ha.2)

include h

private theorem hol_slide {A : Type} [Arcs A] {f : Coord K → A}
    (hol : ∀ a ∈ c.window y, Hol f (disc c.broad a))
    (s : ∀ {a : Coord K}, a ∈ c.window y → ∀ t z, f ((c.chord y).slide t z a) = f a) :
    Hol f (c.window y) := by
  intro a ha hw
  obtain ⟨T, Z, _, _, e⟩ := h.play_arc ha
  apply (hol _ pivot_window (park_arc ha) (fun _ ht => park_window (hw ht))).congr
  intro t ht
  exact (s (a := park (a t)) (hw ht) (T t) (Z t)).symm.trans (congrArg f (e t))

theorem hol_pos : Hol (c.chord y).pos (c.window y) := by
  intro a ha hw
  obtain ⟨T, Z, ht, hz, e⟩ := h.play_arc ha
  have p := h.safe.pos_rate.hol _ pivot_window (park_arc ha)
    (fun _ hu => park_window (hw hu))
  have s : Arc (fun t => ![T t, Z t, 0, 0]) := by
    refine arc_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact ht
    · exact hz
    · exact Arc.const 0
    · exact Arc.const 0
  apply (p.add s).congr
  intro t hu
  exact (h.safe.pos_slide (a := park (a t)) (hw hu) (T t) (Z t)).symm.trans
    (congrArg _ (e t))

theorem hol_atY : Hol (c.chord y).atY (c.targets y) := by
  intro a ha hw
  obtain ⟨T, Z, _, _, e⟩ := h.play_arc ha
  have hp : (pivot y, y) ∈ c.targets y := ⟨pivot_labels,
    show High _ (y - y) from by rw [sub_self]; exact .zero⟩
  apply (h.safe.atY_rate.hol _ hp (park_arc ha)
    (fun _ ht => park_mem (hw ht).1 (hw ht).2)).congr
  intro t ht
  exact (h.safe.atY_slide (a := park (a t)) (hw ht) (T t) (Z t)).symm.trans
    (congrArg _ (e t))

theorem hol_back : Hol (c.chord y).back (c.region y) := by
  intro u ha hw
  have hp : ![0, 0, 0, y] ∈ c.region y :=
    ⟨.zero, show High _ (y - y) from by rw [sub_self]; exact .zero⟩
  have p : Arc (fun t => (c.chord y).back (parked (u t))) := by
    apply h.safe.back_rate.hol _ hp
    · refine arc_pi_iff.mpr fun i => ?_
      fin_cases i
      · exact Arc.const 0
      · exact Arc.const 0
      · exact ha.apply 2
      · exact ha.apply 3
    · intro t ht
      refine high_pi_iff.mpr fun i => ?_
      fin_cases i
      · exact High.zero.sub High.zero
      · exact High.zero.sub High.zero
      · exact (hw ht).1.sub High.zero
      · exact (hw ht).2
  have s : Arc (fun t => (c.chord y).shift (u t 0) (u t 1)) := by
    refine arc_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact (ha.apply 0).add ((Arc.const (c.chord y).q).mul (ha.apply 1))
    · exact (Arc.const (c.chord y).bz).mul (ha.apply 1)
    · exact Arc.const 0
  have g : Arc (fun t => (c.chord y).slide (u t 0) (u t 1)
      ((c.chord y).back (parked (u t)))) :=
    arc_prod_iff.mpr ⟨p.fst.add s, p.snd⟩
  apply g.congr
  intro t ht
  dsimp only
  rw [← h.safe.back_slide (u := parked (u t)) (hw ht), unpark]

end Sector

/-! ## Two scales of estimate

These are price and holomorphy tests for a function on the label
and affine coordinates. Either one lets us vary the **position**
in the sector, even on arbitrary movements in time and longitude,
preserving precision. If the position is even analytic, apart from
time and longitude, we also keep analyticity.
-/

structure Broad (c : Coil) (y : K) (r : ℝ) {A : Type} [Prices A] [Arcs A]
    (f : Coord K → A) : Prop where
  hol : Hol f (c.window y)
  price {a : Coord K} : a ∈ c.window y → Price r (f a)

structure ShortScale (c : Coil) (y : K) (r : ℝ) {A : Type} [Prices A] [Arcs A]
    (f : Coord K → A) : Prop where
  hol : Hol f {a | c.wavy y a}
  price {a : Coord K} : c.wavy y a → Price r (f a)

variable {r v : ℝ}

section
variable {A : Type} [Prices A] [Arcs A] {f : Coord K → A}

theorem Broad.short (g : Broad c y r f) (h : Sector c y) : ShortScale c y r f :=
  ⟨g.hol.mono (fun _ => h.valid.window), fun hw => g.price (h.valid.window hw)⟩

variable [AddCommGroup A] [Module K A] [Cart A] [ArcTheory]

theorem ShortScale.high (g : ShortScale c y r f) (s : Stroke c y a b v) :
    High (r + v) (f b - f a) := by
  rcases lt_or_ge v 0 with hv | hv
  · exact ((g.price s.dst.wavy).sub (g.price s.src.wavy)).high (by rarith [hv])
  let p : Echo.Stool := ⟨c.depth a, c.Y a, 0, 2 * c.fee, c.fee⟩
  have h := s.src.toSector
  have sub {u} (hu : u ∈ p.rows) : c.short y u := s.src.near hu.1 hu.2
  have hol : Hol (fun u => f ((c.chord y).back u)) p.rows :=
    g.hol.comp (h.hol_back.mono fun _ hu => h.valid.region (sub hu))
      fun _ hu => (h.back (sub hu)).wavy
  rw [← s.src.read, ← s.dst.read]
  apply Echo.high_sub_rows hol (fun _ hu => g.price (h.back (sub hu)).wavy)
    _ _ s.depth s.angle
  · exact ⟨mem_disc_self, mem_disc_self⟩
  · exact ⟨s.depth.mono (le_add_of_nonneg_right hv), s.angle.mono (le_add_of_nonneg_right hv)⟩

/-- A Liouville observation along the two translation axes. -/
theorem ShortScale.same (g : ShortScale c y r f)
    (ha : Site c y a) (hb : Site c y b)
    (ex : c.depth b = c.depth a) (ey : c.Y b = c.Y a) :
    f b = f a := by
  apply eq_of_price
  intro p
  exact (g.high (stroke_any (v := p - r) ha hb ex ey)).price.mono (by rarith)

theorem ShortScale.arc (g : ShortScale c y r f) {a} (l : Line c y a) :
    Arc (fun t => f (a t)) := by
  let u (t : K) := parked (c.spindle.play (a t))
  have au : Arc u := by
    refine arc_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact Arc.const 0
    · exact Arc.const 0
    · exact l.depth
    · exact l.angle
  have sh {t} (ht : t ∈ delta) : c.short y (u t) := (l.site t ht).short
  have h := l.start.toSector
  have ab := h.hol_back au (fun _ ht => h.valid.region (sh ht))
  apply (g.hol ab fun _ ht => (h.back (sh ht)).wavy).congr
  intro t ht
  refine g.same (l.site t ht) (h.back (sh ht)) ?_ ?_
  · rw [Coil.depth, h.play (sh ht)]
    rfl
  · rw [Coil.Y, h.play (sh ht)]
    rfl

/-- Broad control allows stronger precision. -/
theorem Broad.high (g : Broad c y r f) (s : Stroke c y a b v) :
    High (r + (c.fee + v - c.broad)) (f b - f a) := by
  let p : Echo.Stool := ⟨0, y, 0, c.broad, c.broad⟩
  have iff {u} : u ∈ p.rows ↔ u ∈ c.region y := by
    rw [Echo.Stool.mem_rows]
    dsimp only [p]
    rw [sub_zero]
    rfl
  have h := s.src.toSector
  have m {u} (hu : u ∈ p.rows) := h.safe.window (iff.mp hu)
  have hol : Hol (fun u => f ((c.chord y).back u)) p.rows :=
    g.hol.comp (h.hol_back.mono (fun _ => iff.mp)) fun _ => m
  rw [← s.src.read, ← s.dst.read]
  exact Echo.high_sub_rows hol (fun _ hu => g.price (m hu))
    (iff.mpr (h.valid.region s.src.short)) (iff.mpr (h.valid.region s.dst.short))
    (s.depth.mono (by dsimp only [p]; rarith [h.valid.fee_pos]))
    (s.angle.mono (by dsimp only [p]; rarith))

theorem Broad.arc (g : Broad c y r f) {a} (l : Line c y a) :
    Arc (fun t => f (a t)) :=
  (g.short l.start.toSector).arc l

end

/-! ## A few price and width observations -/

theorem two : ExactPrice 0 (2 : K) :=
  ⟨.ofNat _, (ExactPrice.one (A := K)).low.of_abs_le (by norm_num)⟩

theorem near_one {a b x : K} (hx : x ∈ Set.Icc a b)
    (ha : 0.5 ≤ a := by norm_num) (hb : b ≤ 2 := by norm_num) :
    ExactPrice 0 x := by
  have lo := ha.trans hx.1
  have hx0 := le_trans (by norm_num : (0 : K) ≤ 0.5) lo
  constructor
  · apply two.price.of_abs_le
    rw [abs_of_nonneg hx0]
    exact hx.2.trans (hb.trans (le_abs_self _))
  · simpa only [neg_zero] using two.inv.low.of_abs_le
      (show |(2 : K)⁻¹| ≤ |x| from le_trans (by norm_num) (lo.trans (le_abs_self _)))

theorem window_disc {p : Pattern} (ha : a ∈ p.window y) :
    disc p.broad a ⊆ p.window y := by
  intro a' ha'
  change High _ (a' - a) at ha'
  constructor
  · change High _ _
    rw [← sub_add_sub_cancel (a'.1 2) (a.1 2)]
    exact (ha'.fst.apply 2).add ha.1
  · rw [← sub_add_cancel a'.2 a.2]
    exact ha'.snd.add ha.2

theorem window_wide {p : Pattern} : WideZ (p.window y) :=
  ⟨_, fun _ => window_disc⟩

theorem unit_last : Wing.unit 3 = ((0, 1) : Coord K) := by
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

/-! ## The broad chord quantities -/

namespace Sector
variable (h : Sector c y)
include h

theorem w : Broad c y 0 (c.chord y).w :=
  ⟨h.hol_slide h.safe.w_rate.hol h.safe.w_slide, h.safe.toOptic.w⟩

theorem pol : Broad c y 0 (c.chord y).pol :=
  ⟨h.hol_slide h.safe.pol_rate.hol h.safe.pol_slide, h.safe.toOptic.pol⟩

theorem τ : Broad c y 0 (c.chord y).τ :=
  ⟨h.hol_slide h.safe.τ_rate.hol h.safe.τ_slide, h.safe.τ_price⟩

theorem dτ : Broad c y 0 (c.chord y).dτ :=
  ⟨h.hol_slide h.safe.dτ_rate.hol h.safe.dτ_slide,
   fun ha => (near_one (h.safe.dτ_bound ha)).price⟩

theorem ht : Broad c y 0 (c.chord y).ht :=
  ⟨h.hol_slide h.safe.ht_rate.hol h.safe.ht_slide,
   fun ha => (near_one (h.safe.ht_bound ha)).price⟩

theorem jac [ArcTheory] : Broad c y 0 (c.chord y).jac := by
  refine ⟨?_, h.safe.toCharted.jac⟩
  intro a ha hw
  exact arc_matrix_iff.mpr fun i j =>
    (h.hol_pos.hol_difZ_const window_wide (Wing.unit j) ha hw).apply i

theorem vel [ArcTheory] : Broad c y 0 (c.chord y).vel := by
  refine ⟨h.hol_pos.hol_difZ_const window_wide (0, 1), fun ha => ?_⟩
  rw [Chord.vel, ← unit_last]
  exact price_pi_iff.mpr fun i => price_matrix_iff.mp (h.jac.price ha) i 3

end Sector

/-! ## Short-scale estimates -/

theorem seconds (c : Coil) (y : K) :
    ShortScale c y c.fee (fun a => a.2) :=
  ⟨fun _ h _ => h.snd, fun ha => ha.2⟩

namespace Sector
variable (h : Sector c y)
include h

theorem crest : ShortScale c y 0 (fun a => c.crest a.1) := by
  have e {a : Coord K} (g : c.wavy y a) :
      c.crest a.1 = ((a.1 2 - y) / (c.chord y).bx) / c.diam := by
    rw [Coil.crest, (h.tuned.labels h.center g.1).crest, Chord.crest]
  constructor
  · intro a ha hw
    have numerator := ((ha.fst.apply 2).sub (.const y)).mul (.const (c.chord y).bx⁻¹)
    apply (numerator.mul (.const c.diam⁻¹)).congr
    intro t ht
    simpa only [div_eq_mul_inv] using (e (hw ht)).symm
  · intro a ha
    rw [e ha]
    simpa only [sub_zero, sub_self] using
      ((Price.div ha.1 (near_one h.safe.bx).low).div h.valid.diam.low)

theorem τ_short : ShortScale c y c.fee (c.chord y).τ := by
  refine ⟨(h.τ.short h).hol, fun {a} ha => ?_⟩
  rw [← sub_add_cancel ((c.chord y).τ a) ((c.chord y).dτ (pivot y, 0) * a.2)]
  apply ((h.safe.toShape.τ_short ha).mono (by rarith [h.valid.buffer_pos])).add
  simpa only [zero_add] using (h.dτ.price pivot_window).mul ha.2

end Sector

/-! ## Marker costs -/

open Signals

theorem low_small {x : K} (h : 1e-9 ≤ x) : Low 0 x := by
  have p : Price 0 (1000000000 : K) := .ofNat _
  simpa only [neg_zero] using
    (p.inv (by norm_num)).of_abs_le
      (show |(1000000000 : K)⁻¹| ≤ |x| from
        le_trans (by norm_num) (h.trans (le_abs_self _)))

private theorem low_fuzz : Low 0 fuzz := by
  unfold fuzz
  simpa only [mul_zero, neg_zero] using (two.pow 10240).inv.low

private theorem low_half_fuzz : Low 0 (0.5 * fuzz) := by
  simpa only [add_zero] using (low_small (x := 0.5) (by norm_num)).mul low_fuzz

theorem price01 {x : K} (h : x ∈ Set.Icc 0 1) : Price 0 x :=
  Price.one.of_le h.1 h.2

section
variable [ElemTheory] {x x' lo hi : K}

theorem hol_rise (h : Low r (hi - lo)) :
    Hol (rise lo hi) (disc r x) := by
  unfold rise
  apply (hol_smoothTransition ((x - lo) / (hi - lo))).comp
  · simp only [div_eq_mul_inv]
    exact (Hol.id.sub (.const _)).mul (.const _)
  · intro y hy
    change High 0 ((y - lo) / (hi - lo) - _)
    rw [← sub_div, sub_sub_sub_cancel_right]
    simpa only [sub_self] using High.div hy h

theorem hol_fall (h : Low r (hi - lo)) :
    Hol (fall lo hi) (disc r x) := (Hol.const 1).sub (hol_rise h)

theorem hol_beam (roof : Bool) : Hol (beam roof) (disc 0 x) := by
  exact (hol_rise (low_small (by cases roof <;> norm_num [C]))).mul
    (hol_fall (by rw [add_sub_cancel_left]; exact low_half_fuzz))

theorem hol_shell (roof : Bool) : Hol (shell roof) (disc 0 x) := by
  unfold shell
  apply (hol_rise (low_small _)).mul
  · apply hol_fall
    rw [show Signals.M roof + fuzz - (Signals.M roof + 0.5 * fuzz) = 0.5 * fuzz by ring]
    exact low_half_fuzz
  · cases roof <;> norm_num [C]

theorem hol_seat (roof : Bool) : Hol (seat roof) (disc 0 x) := by
  unfold seat
  apply (hol_rise (low_small _)).mul
  · apply hol_fall
    rw [show Signals.M roof + 2 * fuzz - (Signals.M roof + fuzz) = fuzz by ring]
    exact low_fuzz
  · cases roof <;> norm_num [C]

theorem hol_switch :
    Hol (Signals.switch c.toPattern c.toThread y) (disc 0 x) :=
  (Hol.const _).mul (hol_rise (low_small (by norm_num)))

variable [ArcTheory]

theorem high_rise (h : Low r (hi - lo)) (hd : High r (x' - x)) :
    High 0 (rise lo hi x' - rise lo hi x) := by
  simpa only [zero_add, sub_self] using
    (hol_rise h).high_sub_disc (fun _ _ => price01 (rise_range ..))
      hd mem_disc_self hd

theorem high_seat (roof : Bool) (hd : High 0 (x' - x)) :
    High 0 (seat roof x' - seat roof x) := by
  simpa only [zero_add, sub_self] using
    (hol_seat roof).high_sub_disc (fun _ _ => price01 (seat_range ..))
      hd mem_disc_self hd

end

theorem low_mid {t : Taper K} (g : Low r (t.hi - t.lo)) :
    Low r (t.mid - t.lo) ∧ Low r (t.hi - t.mid) := by
  have h : Low r ((t.hi - t.lo) / 2) := by
    simpa only [sub_zero] using g.div two.price two.ne_zero
  rw [Taper.mid,
    show (t.lo + t.hi) / 2 - t.lo = (t.hi - t.lo) / 2 by ring,
    show t.hi - (t.lo + t.hi) / 2 = (t.hi - t.lo) / 2 by ring]
  exact ⟨h, h⟩

/-! ## Illumination persistence -/

section
variable [ArcTheory] [ElemTheory]
open Stave

omit [ElemTheory] in
theorem Stroke.crest (s : Stroke c y a b v) :
    High v (c.crest b.1 - c.crest a.1) := by
  simpa only [zero_add] using s.src.toSector.crest.high s

theorem Stroke.light (s : Stroke c y a b 0)
    (hd : High 0 (rise c.taper.lo c.taper.mid (c.depth b) -
      rise c.taper.lo c.taper.mid (c.depth a))) :
    High 0 (c.wing.chart.light b - c.wing.chart.light a) := by
  rw [s.src.tuned.lit.light s.dst.wave, s.src.tuned.lit.light s.src.wave]
  unfold Signals.light
  rw [← sub_add_sub_cancel _ (seat c.roof (c.crest b.1) * rise _ _ (c.depth a)),
    ← mul_sub, ← sub_mul]
  simpa only [add_zero] using
    ((price01 (seat_range ..)).mul_high hd).add
      ((high_seat c.roof s.crest).mul_price (price01 (rise_range ..)))

/-- Normal taper cost: a bright sector remains bright as we vary
the pocket position narrowly in depth and angle. -/
theorem propagate (h : c.Tuned)
    (hg : Low (2 * c.fee) (c.taper.hi - c.taper.lo))
    (ha : Bright (c.wing.chart.light a))
    (hx : High (2 * c.fee) (u 2 - c.depth a)) (hy : High c.fee (u 3 - c.Y a)) :
    let y := c.spindle.center a.1
    let b := (c.chord y).back u
    Stroke c y a b 0 ∧ c.spindle.play b = u ∧ Bright (c.wing.chart.light b) ∧
      High 0 (c.wing.chart.light b - c.wing.chart.light a) := by
  intro y b
  have ga : Site c y a := Site.at_center h (h.lit.wavy ha.pos)
  obtain ⟨s, e⟩ := ga.proceed (u := u) (le_refl _) (by rwa [add_zero]) (by rwa [add_zero])
  have l := s.light (high_rise (low_mid hg).1 (by simpa only [add_zero] using s.depth))
  exact ⟨s, e, ha.congr l, l⟩

end

/-! ## Line markings -/

/-- Pay the buffer on a line, to ride past a guard. -/
structure Taut (c : Coil) (y : K) (a : K → Coord K) : Prop extends Line c y a where
  stroke : ∀ t ∈ delta, Stroke c y (a 0) (a t) c.buffer

/-- Pay taper. -/
structure Sharp (c : Coil) (y : K) (a : K → Coord K) : Prop extends Taut c y a where
  lower : Arc (fun t => rise c.taper.lo c.taper.mid (c.depth (a t)))
  upper : Arc (fun t => rise c.taper.mid c.taper.hi (c.depth (a t)))

theorem Site.center_eq (h : Site c y a) : c.spindle.center a.1 = y :=
  (h.tuned.labels h.center h.wavy.1).center

theorem Site.switch_eq (h : Site c y a) :
    c.switch a.1 = Signals.switch c.toPattern c.toThread y (c.crest a.1) := by
  rw [Coil.switch, h.center_eq]

theorem Sector.rise [Jump] (h : Sector c y) :
    (c.chord y).Rise c.toPattern y c.toThread :=
  Jump.chord c.toThread h.valid h.tuned.thread.k
    (h.tuned.thread.ribbon.pocket h.center) h.safe

theorem Sector.switch_price [Jump] (h : Sector c y) (x) :
    Price c.fee (Signals.switch c.toPattern c.toThread y x) := by
  have p : Price c.fee (2 * c.ℓ) := by
    simpa only [zero_add] using two.price.mul h.valid.length.price
  apply p.of_abs_le
  exact (h.rise.switch_size x).trans ((mul_le_mul_of_nonneg_right (by norm_num)
    h.valid.ℓ_pos.le).trans (le_abs_self _))

theorem fee_half (h : c.Tuned) :
    Low (c.fee + c.buffer) (half c.toPattern) := by
  rw [add_comm]
  exact h.pattern.χ.low.mul h.pattern.length.low

theorem Site.pure (h : Site c y a) : c.Pure a.1 := ⟨y, h.center, h.wavy.1⟩

theorem Stroke.offset [Jump] [ArcTheory] [ElemTheory]
    (s : Stroke c y a b v) (hv : 0 ≤ v) :
    High (c.fee + v) (c.offset b - c.offset a) := by
  rw [Coil.offset, Coil.offset, sub_sub_sub_comm, s.dst.switch_eq, s.src.switch_eq]
  apply ((seconds c y).high s).sub
  simpa only [sub_zero] using hol_switch.high_sub_disc
    (fun _ _ => s.src.toSector.switch_price _) (s.crest.mono hv)
    mem_disc_self s.crest

section
variable [ArcTheory] [ElemTheory] {a : K → Coord K}

omit [ElemTheory] in
theorem Line.crest (l : Line c y a) : Arc (fun t => c.crest (a t).1) :=
  l.start.toSector.crest.arc l

namespace Taut

variable (l : Taut c y a)
include l

omit [ElemTheory] in
theorem crest_maps :
    Set.MapsTo (fun t => c.crest (a t).1) delta (disc 0 (c.crest (a 0).1)) :=
  fun _ ht => (l.stroke _ ht).crest.mono l.start.valid.buffer_pos.le

theorem offset : Arc (fun t => c.offset (a t)) := by
  have sw := hol_switch (c := c) (y := y) l.toLine.crest l.crest_maps
  exact ((seconds c y).arc l.toLine).sub
    (sw.congr fun _ ht => (l.site _ ht).switch_eq.symm)

theorem shine : Arc (fun t => c.wing.shine (a t).1) :=
  (hol_beam c.roof l.toLine.crest l.crest_maps).congr fun _ ht =>
    (l.start.tuned.lit.beam (l.site _ ht).pure).symm

variable [Jump]

theorem offset_maps :
    Set.MapsTo (fun t => c.offset (a t)) delta (disc (c.fee + c.buffer) (c.offset (a 0))) :=
  fun _ ht => (l.stroke _ ht).offset l.start.valid.buffer_pos.le

local notation "s" => half c.toPattern

theorem hinge : Arc (fun t => c.wing.hinge (a t)) := by
  have g : Low (c.fee + c.buffer) (s - -s) := by
    simpa only [sub_neg_eq_add, zero_add, two_mul] using
      two.low.mul (fee_half l.start.tuned)
  exact (hol_rise g l.offset l.offset_maps).congr fun _ ht =>
    (l.start.tuned.lit.hinge (l.site _ ht).pure).symm

theorem plus : Arc (fun t => c.wing.warp.plus (c.wing.warp.bend (a t))) := by
  have g : Low (c.fee + c.buffer) (2 * s - s) := by
    rw [two_mul, add_sub_cancel_right]
    exact fee_half l.start.tuned
  exact (hol_fall g l.offset l.offset_maps).congr fun _ ht =>
    (l.start.tuned.lit.plus (l.site _ ht).pure).symm

theorem minus : Arc (fun t => c.wing.warp.minus (c.wing.warp.bend (a t))) := by
  have g : Low (c.fee + c.buffer) (-s - -(2 * s)) := by
    rw [neg_sub_neg, two_mul, add_sub_cancel_right]
    exact fee_half l.start.tuned
  exact (hol_rise g l.offset l.offset_maps).congr fun _ ht =>
    (l.start.tuned.lit.minus (l.site _ ht).pure).symm

end Taut

omit [ArcTheory] in
theorem Taut.normal (l : Taut c y a)
    (hg : Low (2 * c.fee) (c.taper.hi - c.taper.lo)) : Sharp c y a := by
  have m : Set.MapsTo (c.depth ∘ a) delta (disc (2 * c.fee) (c.depth (a 0))) :=
    fun _ ht => (l.stroke _ ht).depth.mono
      (le_add_of_nonneg_right l.start.valid.buffer_pos.le)
  exact ⟨l, hol_rise (low_mid hg).1 l.depth m, hol_rise (low_mid hg).2 l.depth m⟩

theorem Sharp.light (l : Sharp c y a) : Arc (fun t => c.wing.chart.light (a t)) :=
  ((hol_seat c.roof l.toLine.crest l.toTaut.crest_maps).mul l.lower).congr fun _ ht =>
    (l.start.tuned.lit.light (l.site _ ht).wave).symm

theorem Sharp.canvas (l : Sharp c y a) : Arc (fun t => c.wing.canvas (a t)) :=
  ((hol_shell c.roof l.toLine.crest l.toTaut.crest_maps).mul l.upper).congr fun _ ht =>
    (l.start.tuned.lit.canvas (l.site _ ht).wave).symm

end
end Knot
end

/-!
# Staying in a short-chord sector

We make a local choice through an observation patch in the annulus
of ADS dann. Not topologically local: it includes whole `T, Z` fibers.

* At any encounter with a short wing (bright), we can fix a sector
  and turn for the observation patch (if paid for, in terms of widths).
* We can then use the exact lift formulas of that sector at all observations,
  despite reversal, turns, arbitrary choices of held wings, etc.
* The pose tests are among these cases.

This is a reduction helpful for both the rides (integration)
and the interaction tests (e.g., velocity readings).
-/

open ZoomCalc T.Glide Echo Signals Knot DSL Stave
open scoped Matrix

variable [Zoom]

namespace Tether

/-! ## Paid widths through the taper -/

variable {c : Skein} {p : Stool}

theorem broad_lt (h : c.Spun) : c.broad < c.ζ := by
  unfold Pattern.broad
  linarith only [h.ζ_lo, h.pattern.buffer_pos]

theorem wage (h : c.Spun) : 0 ≤ c.ζ :=
  (h.pattern.broad_pos.trans (broad_lt h)).le

theorem buffer (h : c.Spun) : c.buffer ≤ c.ζ := by
  linarith only [h.ζ_lo, h.pattern.buffer_pos]

theorem cost_scale {p : Pattern} (h : p.Valid) : 10000 * p.cost ≤ p.pitch := by
  linarith only [h.cost_pos, h.buffer_ge, h.room_ge, h.pitch_ge]

theorem rates (h : c.Spun) (g : c.Plausible p) : Rates p c.ζ c.fee :=
  g.rates (wage h) (by rarith [h.ζ_hi, h.pattern.fee_ge, h.pattern.fee_pos])

/-- The narrow taper is constant or the depth width pays its cost. -/
theorem plates (h : c.Spun) (g : c.Plausible p) :
    c.cut ≤ p.r ∨
    (∀ x ∈ disc p.r p.x, x ≤ c.taper.lo) ∨
    (∀ x ∈ disc p.r p.x, c.taper.hi ≤ x) := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have d := lt_of_not_ge hn
  have n := h.narrow (by rarith [g.depth, wage h, d])
  have low : Low p.r p.x :=
    (g.taper.resolve_left (by rarith [d, wage h])).mono (by rarith [wage h])
  rcases le_total p.x 0 with hz | hz
  · left
    intro x hx
    have b := High.abs_lt hx low
    rw [abs_of_nonpos hz, abs_lt] at b
    exact (show x ≤ 0 by linarith only [b.2]).trans n.1
  · right
    intro x hx
    have pHi : High p.r c.taper.hi := by
      rw [← sub_add_cancel c.taper.hi c.taper.lo]
      exact (h.gap.price.add n.2).high d
    have b := (pHi.sub hx).abs_lt low
    rw [abs_of_nonneg hz, abs_lt] at b
    linarith only [b.2]

theorem taper [ElemTheory] (h : c.Spun) (g : c.Plausible p) :
    Hol (rise c.taper.lo c.taper.mid) (disc p.r p.x) ∧
    Hol (rise c.taper.mid c.taper.hi) (disc p.r p.x) := by
  have a := h.taper.lower
  have b := h.taper.upper
  rcases plates h g with l | pl | pl
  · have m := low_mid (h.gap.low.mono l)
    exact ⟨hol_rise m.1, hol_rise m.2⟩
  · exact ⟨(Hol.const 0).congr fun _ hx => (rise_zero a (pl _ hx)).symm,
      (Hol.const 0).congr fun _ hx => (rise_zero b ((pl _ hx).trans a.le)).symm⟩
  · exact ⟨(Hol.const 1).congr fun _ hx => (rise_one a (b.le.trans (pl _ hx))).symm,
      (Hol.const 1).congr fun _ hx => (rise_one b (pl _ hx)).symm⟩

/-! ## Around a short site

`Y` (argument to `mark`, etc.) is now an angle shift by turns.
`y` is still the sector center before reversal.
`u` is a pocket position.
-/

/-- Pre-reversal position for a sector observation. -/
def mark (c : Skein) (Y t z : K) (u : K4) : K4 :=
  c.place (u + ![t, z, 0, Y])

/-- Site for this choice of shift. -/
def read (c : Skein) (y Y t z : K) (u : K4) : Coord K :=
  (c.chord y).back (mark c Y t z u)

/-- Angle argument of the mark. -/
def angle (c : Skein) (Y : K) (u : K4) : K := sign c.toCoil * (u 3 + Y)

structure Here (c : Skein) (y Y : K) (u : K4) : Prop where
  depth : Price (2 * c.fee) (u 2)
  angle : Price c.fee (angle c Y u - y)

/-- On a short site (before choosing time/longitude shift). -/
structure Knotting (c : Skein) (y Y : K) (u : K4) (a : Coord K) : Prop extends
    Site c.toCoil y a where
  depth : c.depth a = u 2
  angle : c.Y a = angle c Y u

theorem price_sign (c : Coil) : Price 0 (sign c) := by
  unfold sign
  split
  · exact Price.one.neg
  · exact Price.one

variable {y Y : K} {u v : K4} {a b : Coord K}

theorem mark_depth (t z : K) : mark c Y t z u 2 = u 2 := by
  rw [mark, Coil.place_depth]
  exact add_zero _

theorem mirror_sq (c : Coil) : mirror c * mirror c = 1 := by
  rw [mirror, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [sign_mul_sign]

theorem place_place (c : Coil) (u : K4) : c.place (c.place u) = u := by
  rw [← mirror_mulVec, ← mirror_mulVec, Matrix.mulVec_mulVec, mirror_sq, Matrix.one_mulVec]

theorem place_angle (c : Coil) (u : K4) : c.place u 3 = sign c * u 3 := by
  rw [← mirror_mulVec, mirror, Matrix.mulVec_diagonal]
  rfl

theorem mark_angle (t z : K) : mark c Y t z u 3 = angle c Y u := by
  rw [mark, place_angle]
  rfl

theorem high_angle {r : ℝ} (g : High r (v 3 - u 3)) :
    High r (angle c Y v - angle c Y u) := by
  rw [angle, angle, ← mul_sub, add_sub_add_right_eq_sub]
  simpa only [zero_add] using (price_sign _).mul_high g

theorem Knotting.here (i : Knotting c y Y u a) : Here c y Y u :=
  ⟨i.depth ▸ i.short.1, i.angle ▸ i.short.2⟩

namespace Here

theorem keep (i : Here c y Y u) (hx : High (2 * c.fee) (v 2 - u 2))
    (hy : High c.fee (v 3 - u 3)) : Here c y Y v := by
  constructor
  · rw [← sub_add_cancel (v 2) (u 2)]
    exact hx.price.add i.depth
  · rw [← sub_add_sub_cancel (Tether.angle _ _ v) (Tether.angle _ _ u)]
    exact (high_angle hy).price.add i.angle

variable (i : Here c y Y u) (h : Sector c.toCoil y)

include i

theorem short (t z) : c.short y (mark c Y t z u) :=
  ⟨by rw [mark_depth]; exact i.depth, by rw [mark_angle]; exact i.angle⟩

include h

theorem band : u ∈ c.b.pocketBand := by
  apply Cove.band h.valid.regular
  exact i.depth.high (h.valid.cost_lt_broad.trans h.valid.broad_lt_two)

theorem pocket (t z) : c.pocket (read c y Y t z u) = u + ![t, z, 0, Y] := by
  rw [Coil.pocket, read, h.play (i.short ..), mark, place_place]

theorem reading (t z) : Knotting c y Y u (read c y Y t z u) :=
  ⟨h.back (i.short ..),
   by rw [Coil.depth, read, h.play (i.short ..), mark_depth],
   by rw [Coil.Y, read, h.play (i.short ..), mark_angle]⟩

theorem pos (hY : Turn (Y / c.b.a)) (t z) :
    (knot c.toCoil t z).chart.pos (read c y Y t z u) = c.b.pocketChart u :=
  pos_shift h.tuned (i.reading h t z).wave (i.band h) hY (i.pocket h t z)

end Here

/-! ## Motion on a paid width -/

theorem stroke (hp : c.Plausible p)
    (iu : Knotting c y Y u a) (iv : Knotting c y Y v b)
    (hu : u ∈ p.rows) (hv : v ∈ p.rows) :
    Stroke c.toCoil y a b c.ζ :=
  ⟨iu.toSite, iv.toSite,
    by rw [iv.depth, iu.depth]; exact (Stool.high_x hv hu).mono hp.depth,
    by rw [iv.angle, iu.angle]; exact high_angle ((Stool.high_y hv hu).mono hp.angle)⟩

theorem sharp [ElemTheory] {a : K → Coord K} {u : K → K4}
    (h : c.Spun) (hp : c.Plausible p) (hu : Arc u) (hw : Set.MapsTo u delta p.rows)
    (i : ∀ t ∈ delta, Knotting c y Y (u t) (a t)) :
    Sharp c.toCoil y a := by
  have ax : Arc (c.depth ∘ a) :=
    (hu.apply 2).congr fun _ ht => (i _ ht).depth.symm
  have ay : Arc (fun t => angle c Y (u t)) :=
    (Arc.const _).mul ((hu.apply 3).add (.const _))
  have m : Set.MapsTo (c.depth ∘ a) delta (disc p.r p.x) := by
    intro t ht
    rw [Function.comp_apply, (i t ht).depth]
    exact (hw ht).1
  refine ⟨⟨⟨fun t ht => (i t ht).toSite, ax,
      ay.congr fun _ ht => (i _ ht).angle.symm⟩, ?_⟩,
    (taper h hp).1 ax m, (taper h hp).2 ax m⟩
  intro t ht
  exact (stroke hp (i _ zero_mem_delta) (i _ ht) (hw zero_mem_delta) (hw ht)).mono (buffer h)

theorem high_light [ArcTheory] [ElemTheory]
    (h : c.Spun) (hp : c.Plausible p)
    (iu : Knotting c y Y u a) (iv : Knotting c y Y v b)
    (hu : u ∈ p.rows) (hv : v ∈ p.rows) :
    High 0 (c.wing.chart.light b - c.wing.chart.light a) := by
  apply ((stroke hp iu iv hu hv).mono (wage h)).light
  rw [iv.depth, iu.depth]
  simpa using (taper h hp).1.high_sub_disc (fun _ _ => price01 (rise_range ..))
    hv.1 hu.1 (Stool.high_x hv hu)

end Tether

open Tether

/-- The plot tethered to a short-chord sector. -/
structure Tether (c : Skein) (y Y : K) (p : Stool) : Prop where
  spun : c.Spun
  center : c.Center y
  turn : Turn (Y / c.b.a)
  width : c.Plausible p
  here {u} : u ∈ p.rows → Here c y Y u
  light {u a} : u ∈ p.rows → Knotting c y Y u a → Bright (c.wing.chart.light a)

namespace Tether

variable {c : Skein} {p : Stool} {y Y : K} {u : K4}

/-! ## Making a tether -/

theorem make [ArcTheory] [ElemTheory] {a}
    (h : c.Spun) (hp : c.Plausible p) (hY : Turn (Y / c.b.a))
    (hu : u ∈ p.rows) (iu : Knotting c y Y u a)
    (hb : Bright (c.wing.chart.light a)) :
    Tether c y Y p := by
  refine ⟨h, iu.center, hY, hp, ?_, fun hv iv => hb.congr (high_light h hp iu iv hu hv)⟩
  intro v hv
  have r := rates h hp
  exact iu.here.keep ((Stool.high_x hv hu).mono r.r₀) ((Stool.high_y hv hu).mono r.s₀)

variable {w : Wing K}

theorem bright_lift {z} (h : w.chart.Legal) (g : Bright (w.chart.pad z)) :
    ∃ a, w.chart.pos a = z ∧ Bright (w.chart.light a) := by
  have e : ∃ j, 0 < w.chart.share j z := by
    by_contra! k
    exact not_le_of_gt zero_lt_one
      (by rw [← h.sum_share g.pos]; exact Finset.sum_nonpos fun j _ => k j)
  obtain ⟨j, hj⟩ := e
  exact ⟨_, h.pos_back g.pos hj, (h.light_back g.pos hj).symm ▸ g⟩

/-- At a bright encounter we tether through the entire plot. -/
theorem encounter [ArcTheory] [ElemTheory]
    (h : c.Spun) (hp : c.Plausible p) (hu : u ∈ p.rows) (hu' : u ∈ c.b.pocketBand)
    (hw : c.Holds w) (hl : w.chart.Legal)
    (g : Bright (w.chart.pad (c.b.pocketChart u))) :
    ∃ y Y, Tether c y Y p := by
  obtain ⟨a, e, hb⟩ := bright_lift hl g
  rw [Knot.light hw] at hb
  have s := Site.at_center h.toTuned (h.lit.wavy hb.pos)
  have r := (peer h.toTuned hw s.wave hu' e).symm
  refine ⟨_, _, make h hp r.turn hu ⟨s, (c.pocket_depth a).symm.trans r.depth, ?_⟩ hb⟩
  rw [angle, add_sub_cancel, Coil.pocket, place_angle, ← mul_assoc, sign_mul_sign, one_mul]
  rfl

/-! ## Neighborhoods and lifts -/

variable (g : Tether c y Y p)
include g

theorem sector : Sector c.toCoil y := ⟨g.spun.toTuned, g.center⟩

theorem rates' : Rates p c.ζ c.fee := rates g.spun g.width

theorem band (hu : u ∈ p.rows) : u ∈ c.b.pocketBand := (g.here hu).band g.sector

theorem chord (hu : u ∈ (p.dress (2 * c.fee) c.fee).rows) : Here c y Y u :=
  (g.here p.center_mem).keep hu.1 hu.2

theorem broad (hu : u ∈ (p.dress c.broad c.broad).rows) (t z) :
    mark c Y t z u ∈ c.region y := by
  have i := g.here p.center_mem
  have ex : High c.broad (p.center 2) := i.depth.high g.spun.pattern.broad_lt_two
  have ey : High c.broad (angle c Y p.center - y) :=
    i.angle.high g.spun.pattern.broad_lt_fee
  constructor
  · rw [mark_depth, ← sub_add_cancel (u 2) (p.center 2)]
    exact High.add hu.1 ex
  · rw [mark_angle, ← sub_add_sub_cancel (angle c Y u) (angle c Y p.center)]
    exact High.add (high_angle hu.2) ey

theorem lift (hu : u ∈ p.rows) (hw : c.Holds w) :
    ∃ a, Knotting c y Y u a ∧ w.chart.pos a = c.b.pocketChart u := by
  obtain ⟨t, z, rfl⟩ := as_knot g.spun.toTuned hw
  exact ⟨_, (g.here hu).reading g.sector t z, (g.here hu).pos g.sector g.turn t z⟩

end Tether

/-! ## Tethered poses

The information we use along one pose test. Here we do not need
the turned site lift formulas, just the resulting arc motion
conditions and brightness. `x` is the observation in Cartesian.
-/

structure Walk (c : Skein) (ω : ℝ) (w : K → Wing K) (x u : K → K4)
    (y : K) (a : K → Coord K) : Prop extends Sharp c.toCoil y a where
  spun : c.Spun
  wage : 0 ≤ ω
  limit : ω ≤ 3.5 * c.pitch
  holds (t) : c.Holds (w t)
  legal (t) : (w t).chart.Legal
  pose : Pose c.b c.fee c.cut c.ζ ω u
  cart : Set.EqOn x (c.b.pocketChart ∘ u) delta
  lit : Silo.Tabs.Lit Silo.Tabs.arc x (fun t => (w t).chart) a
  touch : ∀ t ∈ delta, Stroke c.toCoil y (a 0) (a t) c.ζ

namespace Walk
variable {c : Skein} {ω : ℝ} {w : K → Wing K} {x u : K → K4}
    {y : K} {a : K → Coord K}

/-- Seeing a bright encounter, choose the sector and lifts along it. -/
theorem exists_walk [ArcTheory] [ElemTheory]
    (h : c.Spun) (ho : 0 ≤ ω) (hle : ω ≤ 3.5 * c.pitch)
    (hw : ∀ t, c.Holds (w t)) (hl : ∀ t, (w t).chart.Legal)
    (see : c.Sees ω x) (g : ∃ t ∈ delta, Bright ((w t).chart.pad (x t))) :
    ∃ u y a, Walk c ω w x u y a := by
  obtain ⟨u, pose, ex⟩ := see
  obtain ⟨r, hr, hb⟩ := g
  obtain ⟨p, hp, m⟩ := pose.width
  rw [ex hr] at hb
  obtain ⟨y, Y, s⟩ := encounter h hp (m hr) (pose.band hr) (hw _) (hl _) hb
  choose! a i e using fun t ht => s.lift (m ht) (hw t)
  refine ⟨u, y, a, sharp h hp pose.arc m i, h, ho, hle, hw, hl, pose, ex, ?_, ?_⟩
  · intro t ht
    exact ⟨(Knot.light (hw t)).symm ▸ s.light (m ht) (i t ht), (e t ht).trans (ex ht).symm⟩
  · exact fun t ht =>
      stroke hp (i _ zero_mem_delta) (i t ht) (m zero_mem_delta) (m ht)

variable (s : Walk c ω w x u y a) {t : K}
include s

theorem cost : 10000 * c.cost ≤ c.pitch := cost_scale s.spun.pattern

theorem limit' : ω ≤ 4 * c.pitch := by
  linarith only [s.limit, s.spun.pattern.pitch_pos]

theorem fee : ω ≤ c.fee / 2 := by
  rarith [s.limit', s.spun.pattern.fee_ge, s.spun.pattern.pitch_pos]

theorem sweep : Sweep c.b c.cost ω u := by
  obtain ⟨p, g, m⟩ := s.pose.width
  have r := rates s.spun g
  have bound : 10 * c.cost + ω ≤ c.fee := by
    rarith [s.cost, s.limit', s.spun.pattern.fee_ge, s.spun.pattern.pitch_pos]
  exact ⟨s.spun.pattern.regular, s.wage, s.pose.arc, s.pose.band,
    fun _ ht => (Stool.high_x (m ht) (m zero_mem_delta)).mono (by rarith [bound, r.r₀, r.pos]),
    fun _ ht => (Stool.high_y (m ht) (m zero_mem_delta)).mono (bound.trans r.s₀),
    s.pose.angle⟩

theorem position (ht : t ∈ delta) :
    (w t).chart.pos (a t) = c.b.pocketChart (u t) := (s.lit _ ht).2.trans (s.cart ht)

theorem peer (ht : t ∈ delta) : Peer c.b (u t) (c.pocket (a t)) :=
  Knot.peer s.spun.toTuned (s.holds _) (s.site t ht).wave
    (s.pose.band ht) (s.position ht)

theorem shallow : High c.cost (u 0 2) := by
  rw [(s.peer zero_mem_delta).depth, c.pocket_depth]
  exact s.start.short.1.high (s.start.valid.cost_lt_broad.trans s.start.valid.broad_lt_two)

theorem pad (ht : t ∈ delta) : (w t).chart.pad (x t) = c.wing.chart.light (a t) := by
  have l := s.lit t ht
  rw [← l.2, (s.legal t).pad_at l.1.pos, Knot.light (s.holds _)]

theorem bright (ht : t ∈ delta) : Bright ((w t).chart.pad (x t)) := by
  rw [s.pad ht, ← Knot.light (s.holds t)]
  exact (s.lit t ht).1

variable [ArcTheory] [ElemTheory]

theorem moves : Arc x := s.sweep.chart_arc.congr s.cart.symm

/-- Robustness required when observations make further, very small
motions (e.g., mixed encounters trying the different phase slots). -/
theorem sees {b} (hb : 100 * c.cut ≤ b) {z : K → K4}
    (hz : Arc z) (he : ∀ t ∈ delta, High b (z t - x t)) : c.Sees ω z := by
  obtain ⟨p, g, m⟩ := s.pose.width
  have hi : c.ζ ≤ c.fee := by
    rarith [s.spun.ζ_hi, s.spun.pattern.fee_ge, s.spun.pattern.pitch_pos]
  have cut := s.spun.cut_ge
  have fee₀ : 100 * c.cost ≤ c.fee := by
    rarith [s.cost, s.spun.pattern.fee_ge, s.spun.pattern.pitch_pos]
  obtain ⟨v, av, bv, ev, d⟩ := s.sweep.perturb (r := b) s.shallow
    (by rarith [cut, fee₀, hb, s.spun.pattern.cost_pos]) hz
    (fun t ht => by simpa only [s.cart ht, Function.comp_apply] using he t ht)
  refine ⟨v, ⟨av, bv, ?_, ?_⟩, ev.symm⟩
  · -- Cap the two widths at what the perturbation pays.
    have hc : c.cut + c.ζ ≤ b - 3 * c.cost := by
      rarith [hi, cut, fee₀, hb, s.spun.pattern.cost_pos]
    refine ⟨_, g.cap (by rarith [hc, cut]) hc
      (show c.fee + c.ζ ≤ b - 3 * c.cost by rarith [hc, cut, s.spun.pattern.fee_pos]),
      fun t ht => ?_⟩
    exact Stool.keep (p.subset_dress (min_le_left ..) (min_le_left ..) (m ht))
      (((d t ht).apply 2).mono (min_le_right ..)) (((d t ht).apply 3).mono (min_le_right ..))
  · have da (t) (ht : t ∈ delta) : High ω (az c.b (v t) - az c.b (u t)) :=
      high_az s.spun.pattern.regular ((d t ht).apply 1)
        (by rarith [cut, fee₀, hb, s.fee, s.spun.pattern.cost_pos])
    intro t ht
    rw [← sub_add_sub_cancel (az c.b (v t)) (az c.b (u t)),
      ← sub_sub_sub_cancel_right (az c.b (u t)) (az c.b (v 0)) (az c.b (u 0))]
    exact (da t ht).add ((s.pose.angle t ht).sub (da 0 zero_mem_delta))

end Walk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
