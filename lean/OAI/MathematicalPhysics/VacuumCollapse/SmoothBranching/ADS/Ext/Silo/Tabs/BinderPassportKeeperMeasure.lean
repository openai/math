module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs.BinderPassportSound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Geometry probe criterion: clearance and isotropic tests

For background see `Tabs` and `Sound`. Here:

* `SoundTheory`: speeds at encounters; in particular snapshot
  criterion for the sharp speed gaps.
* Clearance and isotropic tests for pairs.
* Isotropic tests for a wing and a palette.

All going towards `Tabs.Theory`, completed in `Keeper`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped RealArith

/-!
# Clearance at encounters

This section proves `Tabs.SoundTheory`. Besides the snapshot argument, we
collect price, holomorphy and motion estimates for rulings and wing
speeds at encounters. They'll also be used for the against-an-older-ruling
part of `Tabs.Theory` (more generally for any tested pairs).

Speed at offset zero has a rough upper bound (magnitude cost a few b)
and analytic width (also a few b). This suffices to propagate strong
clearance. For weak clearance, when the speed is tiny, we again exploit
holomorphy: at each required offset the speed is tiny throughout a
whole disc and hence varies stably relative to that smaller scale.

-/

section
open ZoomCalc DSL Stave

namespace Keeper
open Wing

variable [Zoom]

/-! ## Marker estimates -/

lemma price_I {x : K} (hx : x ∈ Set.Icc 0 1) : Price 0 x := Price.one.of_le hx.1 hx.2

lemma positive {x : K} (hx : Bright x) : 0 < x := by
  obtain ⟨c, hc, h⟩ := hx
  exact lt_of_lt_of_le (by simpa using K.real_strictMono hc) h

lemma visible [ChartTheory] {x : K} (hx : Bright x) : Visible x := visible_iff.mpr hx

lemma glow {x y : K} (hx : Bright x) (hy : High 0 (y - x)) : Bright y := by
  obtain ⟨c, hc, h⟩ := hx
  refine ⟨c / 2, half_pos hc, ?_⟩
  have pos : 0 < K.real (c / 2) := by simpa using K.real_strictMono (half_pos hc)
  have e := hy.abs_lt (ExactPrice.real (half_pos hc).ne').low
  rw [abs_of_pos pos] at e
  have e := (abs_lt.mp e).1
  simp only [map_div₀, map_ofNat] at e ⊢
  linarith only [e, h]

lemma glow_iff {x y : K} (h : High 0 (y - x)) : Bright x ↔ Bright y :=
  ⟨fun hx => glow hx h, fun hy => glow hy h.sub_symm⟩

lemma share {c : Chart K} (h : c.Legal) {x} (hx : Bright (c.pad x)) :
    ∃ j, Bright (c.share j x) := by
  by_contra! hn
  have hh j : c.share j x < K.real (1 / 16) :=
    lt_of_not_ge fun he => hn j ⟨_, by norm_num, he⟩
  have e := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hh j)
  rw [h.sum_share (positive hx)] at e
  norm_num [Branch, map_ofNat] at e

/-- Uniformly controlled real marker -- e.g. pad, share, light. -/
structure Marker {X : Type} [Arcs X] [Prices X] [Sub X] (w : ℝ) (f : X → K) : Prop where
  hol (x) : Hol f (disc w x)
  range (x) : f x ∈ Set.Icc 0 1

namespace Marker
variable [ArcTheory] {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
variable {w : ℝ} {f : X → K}

lemma high (m : Marker w f) {x y} (h : High w (y - x)) : High 0 (f y - f x) :=
  (m.hol x).mapsTo_disc (fun z _ => price_I (m.range z)) h

lemma bright (m : Marker w f) {x y} (h : High w (y - x)) : Bright (f x) ↔ Bright (f y) :=
  glow_iff (m.high h)

lemma quiet (m : Marker w f) {a : K → X} (ha : Arc a) (hm : Set.MapsTo a delta (disc w (a 0))) :
    arc.Quiet 0 (fun t => f (a t)) :=
  arc_quiet.mpr ⟨(m.hol _) ha hm, fun _ ht => m.high (hm ht)⟩

end Marker

/-- Holomorphic field, given price on a given disc. -/
structure Bank {X A : Type} [Prices X] [Arcs X] [Sub X] [Prices A] [Arcs A]
    (w cost : ℝ) (x : X) (f : X → A) : Prop where
  hol : Hol f (disc w x)
  price : ∀ y ∈ disc w x, Price cost (f y)

namespace Bank
variable [ArcTheory] {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {w p : ℝ} {x : X} {f : X → A}

lemma high_sub (b : Bank w p x f) {q : ℝ} {y : X} (h : High q (y - x)) (hq : w ≤ q) :
    High (p + q - w) (f y - f x) :=
  b.hol.high_sub_disc b.price (h.mono hq) mem_disc_self h

lemma price_sub (b : Bank w p x f) {q : ℝ} {y : X} (h : Price q (y - x)) (hq : w < q) :
    Price (p + q - w) (f y - f x) :=
  b.hol.price_sub_disc b.price (h.high hq) mem_disc_self h

end Bank

section
variable [ArcTheory] {b : ℝ} {c : Chart K}

/-- The averaged inverse is controlled at positive pad, by
rescaling directions. -/
lemma inverse_high (hc : Chart.Rich b b c) {x : K4} (hx : 0 < c.pad x)
    {d : K4} (hd : High b d) :
    High 0 (c.inverse x d) := by
  apply High.sum
  intro j _
  rcases (hc.share j x).1.eq_or_lt with hj | hj
  · rw [← hj, zero_smul]
    exact .zero
  suffices High 0 (difZ (c.back j) x d) from
    ((price_I (hc.share j x)).smul_high this).mono (by rarith)
  obtain ⟨p, hp, hd⟩ := hd
  have nz := (mon_pos p).ne'
  have small := ((ExactPrice.mon p).inv.price.smul hd).mono (show 0 ≤ -p + p by rarith)
  have h := (Price.mon p).smul (hc.dif_back hx hj small)
  rw [((hc.back j).hol x |>.at_disc mem_disc_self).difZ_dir_smul,
    smul_inv_smul₀ nz] at h
  exact h.high (by rarith [hp])

lemma dif_pos_low (hc : Chart.Rich b b c) {a : Coord K} (ha : 0 < c.light a) :
    ∃ i, Low b (difZ c.pos a (0, 1) i) := by
  by_contra! hn
  have hx : 0 < c.pad (c.pos a) := (hc.pad_at ha).symm ▸ ha
  have h := inverse_high hc hx (high_pi_iff.mpr fun i => not_low_iff.mp (hn i))
  rw [hc.inv_pos ha] at h
  exact not_low_iff.mpr h.snd ExactPrice.one.low

end

/-! ## Standard ruling -/

end Keeper

variable {ρ : Type}
local notation "V" => (ρ → K)

variable [Zoom]

namespace Standard
open Keeper
variable {b : ℝ} {p : (ρ → K) → Ruling} (h : Standard b p)

include h

lemma padMarker : Marker b (fun z : State ρ => (p z.1).chart.pad z.2) :=
  ⟨h.chart.pad.hol, fun _ => (h.chart.legal _).pad _⟩

lemma shareMarker (j) : Marker b (fun z : State ρ => (p z.1).chart.share j z.2) :=
  ⟨(h.chart.share j).hol, fun _ => (h.chart.legal _).share _ _⟩

variable [ChartTheory] [Finite ρ]

lemma vision : Palette.Vision b b b (palette p 0) :=
  ChartTheory.vision ⟨le_rfl, h.nonneg, h.nonneg, h.nonneg, fun _ => h.chart, fun _ => h.warp⟩

lemma cv : Chart.Vision b b (fun v => (p v).chart) := h.vision.chart ()

lemma wv : Warp.Vision b b (fun v => (p v).chart) (fun v => (p v).warp) := h.vision.warp ()
variable {v : ρ → K} {x : K4}

lemma velocity_price (hx : Bright ((p v).chart.pad x)) : Price (-2 * b) ((p v).velocity x) :=
  (h.vision.velocity_price (b := ()) (v := v) (positive hx)).mono (by rarith)

variable [ArcTheory]

lemma velocityBank (hx : Bright ((p v).chart.pad x)) :
    Bank (5 * b) (-2 * b) (v, x) (fun z => (p z.1).velocity z.2) where
  hol := (h.vision.velocity_hol (b := ()) (v := v) (visible hx)).mono (disc_anti (by rarith))
  price z hz :=
    h.velocity_price ((h.padMarker.bright ((mem_disc.mp hz).mono (by rarith [h.nonneg]))).mp hx)

lemma velocity_low (hx : Bright ((p v).chart.pad x)) :
    ∃ i, Low (5 * b) ((p v).velocity x i) := by
  have c := h.chart.legal v
  obtain ⟨j, hj⟩ := share c hx
  let a := (p v).chart.back j x
  have light : 0 < (p v).chart.light a := by
    unfold a
    rw [c.light_back (positive hx) (positive hj)]
    exact positive hx
  obtain ⟨i, hi⟩ := dif_pos_low (h.cv.rich v) light
  have e : (p v).velocity ((p v).chart.pos a) = (p v).speed a :=
    h.vision.velocity_pos (b := ()) (v := v) light
  rw [show (p v).chart.pos a = x from c.pos_back (positive hx) (positive hj)] at e
  rw [e]
  exact ⟨i, (((h.wv.rich v).low_stretch ((p v).warp.bend a)).mul hi).mono (by rarith [h.nonneg])⟩

end Standard

namespace Keeper
open Wing

/-- Facts available for a wing. -/
structure Book (r : Gear) (g : V → K4 → M4) (f : V → Wing K) : Prop where
  rich (v) : (f v).Rich r (g v)
  varies : Wing.Varies r g f
  qual : Wing.Quality r f
  std : Standard r.b (fun v => ruling (f v))
  nominal : UniformZ r.b (Function.uncurry g)

variable {r : Gear} {p : (ρ → K) → Ruling} {g : (ρ → K) → K4 → M4} {f : (ρ → K) → Wing K}
variable {v : ρ → K} {a : Coord K} {z : K}

lemma book [Stave.Theory] [Finite ρ] {s : V → Stave K} (h : Stave.Quality r g s) (e) :
    Book r g (fun v => (s v).wing e) :=
  ⟨fun t => (h.rich t).pen e, h.varies e, h.wing e, standard h e, h.nominal⟩

/-- Center position and offset position, paired with unchanged parameters. -/
abbrev here (f : V → Wing K) (v : V) (a : Coord K) : State ρ := (v, (f v).chart.pos a)

abbrev there (f : V → Wing K) (z : K) (v : V) (a : Coord K) : State ρ := (v, (f v).hit z a)

namespace Book
variable (b : Book r g f)

include b

lemma valid : r.Valid := (b.rich 0).valid

lemma nn : 0 ≤ r.b := b.std.nonneg

lemma nomBank (x : State ρ) : Bank r.b (-r.b) x (Function.uncurry g) :=
  ⟨b.nominal.hol x, fun _ _ => (b.rich _).nominal.price _⟩

lemma hit (ha : (f v).Lit a) (z : K) :
    Price (r.pitch - 2 * r.b) (there f z v a - here f v a) := by
  have d : Price (r.pitch - r.b) ((f v).enter z a - a) := by
    simpa [enter] using (b.rich v).diagram.skew z a
  have m := (b.rich v).motion ha (d.high (by rarith [b.nn, b.valid.lt_pitch])) d
  exact Price.pair (by simp) (m.pos.mono (by rarith))

lemma track {q : ℝ} (hq : r.b ≤ q) (ha : (f v).Lit a) {t y} (hd : High q ((t, y) - (v, a))) :
    (f t).Lit y ∧ High (q - r.b) (here f t y - here f v a) := by
  obtain ⟨d, hq', hd'⟩ := hd
  have m := b.varies.motion ha (hd'.high (lt_of_le_of_lt hq hq')) hd'
  exact ⟨m.lit, High.pair (hd'.fst.high (by rarith [hq', b.nn])) (m.pos.high (by rarith [hq']))⟩

lemma maps_here (ha : (f v).Lit a) :
    Set.MapsTo (Function.uncurry (here f)) (disc (10 * r.b) (v, a)) (disc (5 * r.b) (here f v a)) :=
  fun _ hd => ((b.track (by rarith [b.nn]) ha (mem_disc.mp hd)).2.mono (by rarith [b.nn]))

lemma tracks_there (ha : (f v).Lit a) (z : K) {t y} (hd : (t, y) ∈ disc (10 * r.b) (v, a)) :
    there f z t y ∈ disc (5 * r.b) (here f v a) :=
  ((b.hit (b.track (by rarith [b.nn]) ha (mem_disc.mp hd)).1 z).high
    (by rarith [b.nn, b.valid.lt_pitch])).sub_trans (mem_disc.mp (b.maps_here ha hd))

variable [ArcTheory] [Finite ρ] (s : Standard r.b p)

include s

lemma persist (e : Encounter p f v a) {t y} (hd : High (2 * r.b) ((t, y) - (v, a))) :
    Encounter p f t y := by
  obtain ⟨lit, h⟩ := b.track (by rarith [b.nn]) e.1 hd
  exact ⟨lit, (s.padMarker.bright (h.mono (by rarith))).mp e.2⟩

lemma also (e : Encounter p f v a) {t y} (hd : (t, y) ∈ disc (10 * r.b) (v, a)) :
    Encounter p f t y :=
  b.persist s e ((mem_disc.mp hd).mono (by rarith [b.nn]))

lemma padHit (ha : (f v).Lit a) (z : K) :
    Encounter p f v a ↔ Bright ((p v).chart.pad ((f v).hit z a)) := by
  have h := s.padMarker.bright ((b.hit ha z).high (by rarith [b.nn, b.valid.lt_pitch]))
  exact ⟨fun e => h.mp e.2, fun yes => ⟨ha, h.mpr yes⟩⟩

variable [ChartTheory]

lemma incomingBank (e : Encounter p f v a) :
    Bank (10 * r.b) (-2 * r.b) (v, a) (Function.uncurry (incoming p f)) where
  hol :=
    (s.velocityBank e.2).hol.comp (f := Function.uncurry (here f))
      ((b.std.cv.embark.hol (v, a)).mono (disc_anti (by rarith [b.nn])))
      (b.maps_here e.1)
  price _ hd := s.velocity_price (b.also s e hd).2

lemma measure_price (e : Encounter p f v a) (hz : z ∈ r.band (-1) 1) :
    Price (-4 * r.b) (measured p g f v a z) := by
  have j : Price (-r.b) (fun i => (f v).jac z a i 3) :=
    price_pi_iff.mpr (fun i => ((b.rich v).posed hz e.1).jac.entry i 3)
  have u := s.velocity_price ((b.padHit s e.1 z).mp e)
  exact (j.dotZ (((b.rich v).nominal.price _).mulVec u)).neg.mono (by rarith)

/-- Analyticity of the measured speed, jointly in offset, parameter, position. -/
lemma measure_hol (e : Encounter p f v a) (z : K) :
    Hol (fun t : K × V × Coord K => measured p g f t.2.1 t.2.2 t.1)
      (disc r.offset z ×ˢ disc (10 * r.b) (v, a)) := by
  let S := disc r.offset z ×ˢ disc (10 * r.b) (v, a)
  let H := fun t : K × V × Coord K => there f t.1 t.2.1 t.2.2
  have onStrip : S ⊆ disc r.offset z ×ˢ disc r.b (v, a) :=
    fun _ h => ⟨h.1, disc_anti (by rarith [b.nn]) h.2⟩
  have jac : Hol (fun t => (fun i => (f t.2.1).jac t.1 t.2.2 i 3)) S :=
    hol_pi_iff.mpr (fun i => ((b.varies.jac.hol _ _).mono onStrip).entryZ i 3)
  have hit : Hol H S :=
    Hol.id.snd.fst.pair ((b.varies.hit.hol _ _).mono onStrip)
  have near : Set.MapsTo H S (disc (5 * r.b) (here f v a)) :=
    fun t h => b.tracks_there e.1 t.1 h.2
  have metric := ((b.nominal.hol (here f v a)).mono
    (disc_anti (by rarith [b.nn]))).comp hit near
  have vel := (s.velocityBank e.2).hol.comp hit near
  exact (jac.dotZ (metric.mulVecZ vel)).neg

lemma measure_offset (e : Encounter p f v a) (z : K) :
    Hol (measured p g f v a) (disc r.offset z) :=
  (b.measure_hol s e z).comp (f := fun t => (t, v, a))
    (Hol.id.pair (.const (v, a))) (fun _ h => ⟨h, mem_disc_self⟩)

lemma measureBank (e : Encounter p f v a) (hz : z ∈ r.band (-1) 1) :
    Bank (10 * r.b) (-4 * r.b) (v, a) (fun t => measured p g f t.1 t.2 z) where
  hol :=
    (b.measure_hol s e z).comp (f := fun t => (z, t))
      ((Hol.const z).pair Hol.id) (fun _ h => ⟨mem_disc_self, h⟩)
  price _ hd := b.measure_price s (b.also s e hd) hz

end Book

/-! ## The snapshot test -/

abbrev Window (r : Gear) := r.band (1 / 10) (9 / 10)

abbrev Base (r : Gear) := Set.Icc ((1 / 10) * r.port) ((9 / 10) * r.port)

lemma atop {lo hi} (h : z ∈ Set.Icc (lo * r.port) (hi * r.port)) : z ∈ r.band lo hi := by
  unfold Gear.band
  split
  · exact ⟨0, .zero, by rwa [sub_zero]⟩
  · trivial

lemma zero_band (ok : r.Valid) : (0 : K) ∈ r.band (-1) 1 :=
  atop (by simpa using ok.port_pos.le)

lemma in_band (ok : r.Valid) (hz : z ∈ Window r) : z ∈ r.band (-1) 1 := by
  unfold Window Gear.band at hz
  unfold Gear.band
  split
  · rename_i tile
    rw [ite_eq_left tile] at hz
    obtain ⟨k, hk, h₁, h₂⟩ := hz
    exact ⟨k, hk, by linarith only [ok.port_pos, h₁], by linarith only [ok.port_pos, h₂]⟩
  · trivial

namespace Book
variable [Finite ρ] [ArcTheory] [ChartTheory]
variable (b : Book r g f) (s : Standard r.b p)

include b s

lemma also_weak (e : Encounter p f v a)
    (weak : High (300 * r.b) (measured p g f v a 0))
    {u y} (d : High (500 * r.b) ((u, y) - (v, a))) :
    High (300 * r.b) (measured p g f u y 0) := by
  have sub := (b.measureBank s e (zero_band b.valid)).high_sub d (by rarith [b.nn])
  simpa only [sub_add_cancel] using (sub.mono (by rarith [b.nn])).add weak

lemma snapshot {H : ℝ} (hH : H ≤ r.b)
    (test : ∀ t y, Encounter p f t y → ScoutGap r (measured p g f t y))
    (e : Encounter p f v a) : Gap r H (measured p g f) v a := by
  refine or_iff_not_imp_left.mpr (fun weak z hz => ?_)
  obtain ⟨q, hq, c, hz'⟩ := (test _ _ e).resolve_left weak z hz
  have max := (abs_le.mp hq).2
  refine ⟨q, by rarith [b.nn, b.valid.lt_pitch, max], c, hz', ?_⟩
  -- Improved bound from weak clearance at each point.
  have small : Bank (500 * r.b) (2 * r.pitch - 210 * r.b) (v, a) (fun t => measured p g f t.1 t.2 z) := by
    refine ⟨(b.measureBank s e (in_band b.valid (atop hz))).hol.mono
      (disc_anti (by rarith [b.nn])), ?_⟩
    rintro ⟨u, y⟩ d
    have enc := b.persist s e ((mem_disc.mp d).mono (by rarith [b.nn]))
    have weak' := not_low_iff.mpr (b.also_weak s e (not_low_iff.mp weak) (mem_disc.mp d))
    obtain ⟨t, ht, c', _⟩ := (test _ _ enc).resolve_left weak' z hz
    exact c'.price.mono (by rarith [(abs_le.mp ht).1])
  intro u hu y hy
  have d : High (998 * r.b) ((u, y) - (v, a)) := .pair (mem_disc.mp hu) (mem_disc.mp hy)
  exact (small.high_sub d (by rarith [b.nn])).mono (by rarith [max, hH, b.nn])

lemma sounding : Sounding r p g f where
  hit ha z := (b.hit ha z).snd
  pad d := s.padMarker.bright d
  persist e d := b.persist s e d
  cheap e := s.velocity_price e.2
  low e := s.velocity_low e.2
  hol e := (b.incomingBank s e).hol
  change e _ hq _ _ d := ((b.incomingBank s e).high_sub d hq).mono (by rarith [b.nn])
  change_price e _ hq _ _ d := ((b.incomingBank s e).price_sub d hq).mono (by rarith [b.nn])
  snapshot hH test _ _ := b.snapshot s hH test

end Book

end Keeper

end

section
namespace Keeper
open ZoomCalc DSL

theorem sound [ArcTheory] [Stave.Theory] [ChartTheory] : SoundTheory where
  sounding s h e := (book h e).sounding s

end Keeper
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Silo.Tabs.Keeper.sound

/-!
# Clearance of pairs

Consequences of pair tests. Extend the strong/weak clearance condition
to all tested offsets by motion bounds and periodicity, then obtain the
pair checks even for isotropic probes.
-/

section
open ZoomCalc DSL Stave

namespace Keeper
open Wing
variable [Zoom]
variable {ρ : Type}
local notation "V" => (ρ → K)
variable {r : Gear} {p : (ρ → K) → Ruling} {g : (ρ → K) → K4 → M4} {f : (ρ → K) → Wing K}
variable {v : ρ → K} {a : Coord K} {z : K}

lemma at_price {q : ℝ} {x y : K} (hx : ExactPrice q x) (hd : High q (y - x)) : ExactPrice q y :=
  (show x + (y - x) = y by abel) ▸ hx.add hd

lemma band_thick (ok : r.Valid) (hz : z ∈ Window r) : disc r.offset z ⊆ r.band (-1) 1 := by
  intro t ht
  by_cases tile : r.tiled
  · rw [Window, Gear.band, ite_eq_left tile] at hz
    rw [Gear.band, ite_eq_left tile]
    obtain ⟨k, hk, h₁, h₂⟩ := hz
    have small := (mem_disc.mp ht).abs_lt ((ok.port_low.div (Price.ofNat 10) (by norm_num)).mono (by rarith))
    rw [abs_of_pos (show 0 < r.port / 10 by have := ok.port_pos; positivity)] at small
    obtain ⟨l, u⟩ := abs_lt.mp small
    exact ⟨k, hk, by linarith only [ok.port_pos, h₁, l], by linarith only [u, h₂]⟩
  · rw [Gear.band, ite_eq_right tile]
    trivial

namespace Book
variable (b : Book r g f)

include b

/-- Joint period in offsets for all measurements; untiled means all periods. -/
lemma period {k : K} (hk : r.tiled = true → IntK k) :
    measured p g f v a (z - k) = measured p g f v a z := by
  have skew (t) : (f v).skew (t - k) = (f v).skew t := by
    by_cases tile : r.tiled
    · rw [sub_eq_add_neg, (b.rich v).periods.skew _ _ (cartInt_k.mpr (hk tile).neg)]
    · rw [((b.rich v).plain (Bool.eq_false_iff.mpr tile)).skew]; rfl
  have hit (t y) : (f v).hit (t - k) y = (f v).hit t y := by
    simp only [Wing.hit, enter, skew]
  have jac : (f v).jac (z - k) a = (f v).jac z a := by
    ext i j
    simp only [Wing.jac, Matrix.of_apply]
    apply congrFun _ i
    refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [Prod.fst_add, Prod.snd_add]
    rw [sub_add_eq_add_sub, hit]
  simp only [measured, speed, hit, jac]

lemma reduce (hz : z ∈ Window r) : ∃ k, (r.tiled = true → IntK k) ∧ z - k ∈ Base r := by
  by_cases tile : r.tiled
  · rw [Window, Gear.band, ite_eq_left tile] at hz
    obtain ⟨k, hk, h⟩ := hz
    exact ⟨k, fun _ => hk, h⟩
  · refine ⟨z - 1 / 10 * r.port, fun e => (tile e).elim, ?_⟩
    rw [sub_sub_cancel]
    exact ⟨le_rfl, by linarith only [b.valid.port_pos]⟩

variable [Finite ρ] [ArcTheory] [ChartTheory]
variable (s : Standard r.b p)

include s

lemma offset_change (e : Encounter p f v a) (hz : z ∈ r.band (-1) 1) :
    High (500 * r.b) (measured p g f v a z - measured p g f v a 0) := by
  let u t := (p v).velocity ((f v).hit t a)
  let G t := g v ((f v).hit t a)
  let j t := fun i => (f v).jac t a i 3
  have d := (b.hit e.1 z).sub_trans (b.hit e.1 0).sub_symm
  have atHit t := (b.padHit s e.1 t).mp e
  have du : Price (r.pitch - 9 * r.b) (u z - u 0) :=
    ((s.velocityBank (atHit 0)).price_sub d (by rarith [b.nn, b.valid.lt_pitch])).mono (by rarith)
  have pu : Price (-2 * r.b) (u 0) := s.velocity_price (atHit 0)
  have dg : Price (r.pitch - 4 * r.b) (G z - G 0) :=
    ((b.nomBank _).price_sub d (by rarith [b.nn, b.valid.lt_pitch])).mono (by rarith)
  have pg t : Price (-r.b) (G t) := (b.rich v).nominal.price _
  have pose := (b.rich v).posed hz e.1
  have dj : Price (r.pitch - r.b) (j z - j 0) := price_pi_iff.mpr fun i => pose.jac_small.entry i 3
  have pj : Price (-r.b) (j z) := price_pi_iff.mpr fun i => pose.jac.entry i 3
  have dgu : Price (r.pitch - 10 * r.b) ((G z).mulVec (u z) - (G 0).mulVec (u 0)) := by
    apply Price.sub_trans (b := (G z).mulVec (u 0))
    · rw [← Matrix.mulVec_sub]
      exact ((pg z).mulVec du).mono (by rarith)
    · rw [← Matrix.sub_mulVec]
      exact (dg.mulVec pu).mono (by rarith [b.nn])
  change High _ (-dotProduct (j z) ((G z).mulVec (u z)) - -dotProduct (j 0) ((G 0).mulVec (u 0)))
  rw [← neg_sub']
  apply High.neg
  apply High.sub_trans (b := dotProduct (j z) ((G 0).mulVec (u 0)))
  · rw [← dotProduct_sub]
    exact (pj.dotZ dgu).high (by rarith [b.nn, b.valid.lt_pitch])
  · rw [← sub_dotProduct]
    exact (dj.dotZ ((pg 0).mulVec pu)).high (by rarith [b.nn, b.valid.lt_pitch])

variable {H : ℝ}

/-- Clearance at every tested offset. -/
lemma clearance (hH : H ≤ r.b) (e : Encounter p f v a)
    (gap : Gap r H (measured p g f) v a) (hz : z ∈ Window r) :
    ∃ q ≤ 4 * r.pitch,
      (∀ t ∈ disc r.offset z, ExactPrice q (measured p g f v a t)) ∧
      ∀ w : V × Coord K, High (998 * r.b) (w - (v, a)) →
        High (q + H) (measured p g f w.1 w.2 z - measured p g f v a z) := by
  rcases gap with strong | weak
  · obtain ⟨q, q0⟩ := exists_exact strong.ne_zero
    have hq := q0.price.le strong
    refine ⟨q, by rarith [b.nn, b.valid.lt_pitch, hq], ?_, ?_⟩
    · exact fun _ ht =>
        at_price q0 ((b.offset_change s e (band_thick b.valid hz ht)).mono (by rarith [hq, b.nn]))
    · exact fun w d =>
        ((b.measureBank s e (in_band b.valid hz)).high_sub d (by rarith [b.nn])).mono
          (by rarith [hH, hq, b.nn])
  · obtain ⟨k, hk, h⟩ := b.reduce hz
    obtain ⟨q, hq, qz, qoff, qmove⟩ := weak (z - k) h
    refine ⟨q, hq, ?_, ?_⟩
    · intro t ht
      rw [← b.period hk]
      apply at_price qz
      apply qoff
      rwa [mem_disc, sub_sub_sub_cancel_right]
    · intro w d
      simpa only [b.period hk] using qmove w.1 d.fst w.2 d.snd

lemma relative (hH : H ≤ r.b) (e : Encounter p f v a)
    (gap : Gap r H (measured p g f) v a) (hz : z ∈ Window r) :
    Low (4 * r.pitch) (measured p g f v a z) ∧
    Hol (fun t => (measured p g f v a t)⁻¹) (disc r.offset z) := by
  obtain ⟨q, hq, qz, _⟩ := b.clearance s hH e gap hz
  exact ⟨(qz z mem_disc_self).low.mono hq, (b.measure_offset s e z).inv qz⟩

end Book

/-! ## Following isotropic probes -/

/-- Arc of high-price variation. -/
structure Slow {X : Type} [Sub X] [Prices X] [Arcs X] (w : ℝ) (x : K → X) : Prop where
  arc : Arc x
  maps : Set.MapsTo x delta (disc w (x 0))

section
variable {X Y : Type} [Sub X] [Prices X] [Arcs X] [Sub Y] [Prices Y] [Arcs Y]
variable {w : ℝ} {x : K → X}

lemma Slow.high (h : Slow w x) {t} (ht : t ∈ delta) : High w (x t - x 0) := h.maps ht

lemma Slow.mono (h : Slow w x) {w'} (e : w' ≤ w) : Slow w' x :=
  ⟨h.arc, fun _ ht => (h.high ht).mono e⟩

@[elab_without_expected_type]
lemma Slow.use {Y' : Type} [Arcs Y'] (h : Slow w x) {F : X → Y'} (hf : Hol F (disc w (x 0))) :
    Arc (fun t => F (x t)) := hf h.arc h.maps

lemma Slow.pair (h : Slow w x) {y : K → Y} (k : Slow w y) : Slow w (fun t => (x t, y t)) :=
  ⟨h.arc.pair k.arc, fun _ ht => (h.high ht).pair (k.high ht)⟩

lemma Slow.fst {x : K → X × Y} (h : Slow w x) : Slow w (fun t => (x t).1) :=
  ⟨h.arc.fst, fun _ ht => (h.high ht).fst⟩

lemma Slow.snd {x : K → X × Y} (h : Slow w x) : Slow w (fun t => (x t).2) :=
  ⟨h.arc.snd, fun _ ht => (h.high ht).snd⟩

end

section
variable [ArcTheory] {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
variable {w q p q' : ℝ} {x : K → X} {F : X → K}

lemma Marker.pipe (m : Marker w F) (hx : Slow w x) :
    arc.Quiet 0 (fun t => F (x t)) := m.quiet hx.arc hx.maps

lemma Bank.quiet (b : Bank w p (x 0) F) (hx : Slow q x) (hw : w ≤ q) (hme : q' ≤ p + q - w) :
    arc.Quiet q' (fun t => F (x t)) :=
  arc_quiet.mpr ⟨(hx.mono hw).use b.hol, fun _ ht => (b.high_sub (hx.high ht) hw).mono hme⟩

lemma Bank.clear {H : ℝ} (b : Bank w p (x 0) F) (hx : Slow q x)
    (low : Low q' (F (x 0))) (hw : w ≤ q) (hme : q' + H ≤ p + q - w) :
    Clear arc H (fun t => F (x t)) := by
  obtain ⟨d, c⟩ := exists_exact low.ne_zero
  have Q := b.quiet hx hw (show d + H ≤ _ by rarith [hme, c.price.le low])
  exact ⟨Q.1, d, c, Q.2⟩

end

section
variable [ArcTheory] [ChartTheory] [Finite ρ]

/-- Pick a bright branch over a bright-centered arc. -/
lemma follow {b : ℝ} (s : Standard b p) {x : K → State ρ} (hx : Slow (1000 * b) x)
    (br : Bright ((p (x 0).1).chart.pad (x 0).2)) :
    ∃ a, Tabs.Lit arc (fun t => (x t).2) (fun t => (p (x t).1).chart) a ∧
      Slow (999 * b) (fun t => ((x t).1, a t)) := by
  obtain ⟨j, hj⟩ := share (s.chart.legal _) br
  have small := hx.mono (show b ≤ _ by rarith [s.nonneg])
  refine ⟨fun t => (p (x t).1).chart.back j (x t).2, ?_, ?_, ?_⟩
  · intro t ht
    have pad := (s.padMarker.bright (small.high ht)).mp br
    have share' := ((s.shareMarker j).bright (small.high ht)).mp hj
    have h := s.chart.legal (x t).1
    rw [h.light_back (positive pad) (positive share')]
    exact ⟨pad, h.pos_back (positive pad) (positive share')⟩
  · exact small.use ((s.cv.land j).hol _)
  · exact fun _ ht => s.cv.maps_land (by rarith [s.nonneg]) (visible br) (visible hj)
      ((hx.high ht).mono (by rarith))

lemma Book.check (b : Book r g f) (s : Standard r.b p) {H} (hH : H ≤ r.b)
    (hz : z ∈ Window r) {x : K → V × Coord K} (hx : Slow (999 * r.b) x) (lit : (f (x 0).1).Lit (x 0).2)
    (gap : Encounter p f (x 0).1 (x 0).2 → Gap r H (measured p g f) (x 0).1 (x 0).2) :
    Check arc H
      (fun t => (p (x t).1).chart.pad ((f (x t).1).hit z (x t).2))
      (fun t => measured p g f (x t).1 (x t).2 z) := by
  have small := hx.mono (show 10 * r.b ≤ _ by rarith [b.nn])
  constructor
  · have hit : Slow r.b (fun t => there f z (x t).1 (x t).2) := by
      refine ⟨hx.arc.fst.pair ((b.varies.hit.hol z (x 0)) ((Arc.const z).pair hx.arc)
        (fun _ ht => ⟨mem_disc_self, (hx.high ht).mono (by rarith [b.nn])⟩)), ?_⟩
      intro t ht
      exact ((mem_disc.mp (b.tracks_there lit z (small.maps ht))).sub_trans
        (mem_disc.mp (b.tracks_there lit z mem_disc_self)).sub_symm).mono (by rarith [b.nn])
    exact Or.inr (s.padMarker.pipe hit)
  · intro bright
    have e := (b.padHit s lit z).mpr bright
    obtain ⟨q, _, qz, qm⟩ := b.clearance s hH e (gap e) hz
    exact ⟨small.use (b.measureBank s e (in_band b.valid hz)).hol,
      arc_firm.mpr ⟨q, qz _ mem_disc_self, fun t ht => qm (x t) ((hx.high ht).mono (by rarith [b.nn]))⟩⟩

end

/-! ## The mast and sail -/

lemma one_bright : Bright (1 : K) := ⟨1, by norm_num, by simp⟩

lemma stay [ArcTheory] {F : K → K} (ha : Arc F)
    (either : ∀ t ∈ delta, F t = 0 ∨ F t = 1) (h0 : F 0 = 1) {t} (ht : t ∈ delta) : F t = 1 := by
  refine (either t ht).resolve_left (fun eq => ?_)
  have price : ∀ t ∈ delta, Price 0 (F t) := by
    intro u hu
    rcases either u hu with e | e <;> rw [e]
    · exact .zero
    exact .one
  have small := ha.high_sub price zero_mem_delta ht
  rw [h0, eq, sub_zero] at small
  exact not_low_iff.mpr small ExactPrice.one.low

structure Scene (r : Gear) (g : V → K4 → M4) (l : V → Stave K) (m : V → Mast) : Prop where
  stave : Stave.Quality r g l
  mast : Mast.Quality r l m

namespace Scene
variable {l : (ρ → K) → Stave K} {m : (ρ → K) → Mast}
variable (d : Scene r g l m)

include d

lemma ok : r.Valid := (d.stave.legal 0).valid

lemma nn : 0 ≤ r.b := d.ok.cost_nonneg.trans d.ok.cost_le

lemma mark : Marker r.b (fun x : State ρ => (m x.1).mark x.2) :=
  ⟨d.mast.mark.hol, fun _ => (d.mast.legal _).mark _⟩

lemma sail (v) : (l v).sail.Legal r (g v) := (d.stave.legal _).sail

lemma nominal (v) : Nominal r (g v) := (d.stave.legal _).nominal

lemma flag {x} (br : Bright ((m v).mark x)) : Bright ((l v).sail.flag x) :=
  (d.mast.legal v).flag br ▸ one_bright

lemma book [Stave.Theory] [Finite ρ] (e) : Book r g (fun v => (l v).wing e) := Keeper.book d.stave e

variable [Finite ρ] [ArcTheory] {x : K4}

lemma freq (br : Bright ((m v).mark x)) :
    Bank r.b (-r.pitch - r.b) (v, x) (fun y => (l y.1).sail.freq y.2) where
  hol := d.stave.freq.hol _
  price _ hd := (d.sail _).freq (d.flag ((d.mark.bright (mem_disc.mp hd)).mp br))

variable [ChartTheory] (s : Standard r.b p)

include s

lemma sailBank (br : Bright ((m v).mark x)) (pad : Bright ((p v).chart.pad x)) :
    Bank (5 * r.b) (-r.pitch - 3 * r.b) (v, x) (fun y => (l y.1).sail.speed (p y.1).velocity y.2) where
  hol :=
    ((d.freq br).hol.mono (disc_anti (by rarith [d.nn]))).dotZ (s.velocityBank pad).hol
  price _ hd :=
    (((d.freq br).price _ (disc_anti (by rarith [d.nn]) hd)).dotZ
      ((s.velocityBank pad).price _ hd)).mono (by rarith)

variable {H : ℝ} {P : Weather ρ} {ride : (ρ → K) → K4 → K}
variable (k : Match P r H g l m (fun v => (p v).chart) (fun v => (p v).velocity) ride)

include k

/-- The pairing checks apply to the entire weather. -/
lemma beat [Stave.Theory] (hH : H ≤ r.b) {a : Probe ρ} (ha : a ∈ P) :
    Beat a.scale r H (fun i => (a.visit i).2)
      (fun i => g (a.visit i).1) (fun i => l (a.visit i).1) (fun i => m (a.visit i).1)
      (fun i => (p (a.visit i).1).chart) (fun i => (p (a.visit i).1).velocity)
      (fun i => ride (a.visit i).1) := by
  by_cases mem : a ∈ iso (1000 * r.b)
  swap
  · exact k.checks a ⟨ha, mem⟩
  obtain ⟨t, ⟨arcT, maps⟩, rfl⟩ := mem
  have slow : Slow (1000 * r.b) t := ⟨arcT, maps⟩
  constructor
  · intro e z hz br
    obtain ⟨w, lit, sw⟩ := follow (d.book e).std slow br
    exact ⟨w, lit, (d.book e).check s hH hz sw (lit 0 zero_mem_delta).1
      (fun E => k.gap e E.1 E.2)⟩
  · intro br
    have small := slow.mono (show r.b ≤ _ by rarith [d.nn])
    by_cases pad : Bright ((p (t 0).1).chart.pad (t 0).2)
    swap
    · exact Or.inl fun i hi bi => (pad ((s.padMarker.bright (small.high hi)).mpr bi)).elim
    rcases k.decide pad br with eq | eq
    · exact Or.inr ⟨Or.inr (s.padMarker.pipe small), fun _ =>
        (d.sailBank s br pad).clear (x := t) slow (k.sail pad br eq)
          (by rarith [d.nn]) (by rarith [d.nn, hH])⟩
    · have rt : Arc (fun i => ride (t i).1 (t i).2) := by
        simpa only [KC.ofK_re] using (k.coeff.ray ha).1
      exact Or.inl fun i hi _ => stay rt
        (fun _ hj => k.decide ((s.padMarker.bright (small.high hj)).mp pad)
          ((d.mark.bright (small.high hj)).mp br)) eq hi

end Scene

end Keeper

end

/-!
# Why isotropic probes work

Given quality alone, the base weather of isotropic probes always
satisfies the solo tests. We follow bright branches as in the pair
argument. Quantities of notable magnitude that enter as divisors
have high relative stability directly from Cauchy estimates; matrix
arguments are also on a single bright branch.
-/

open ZoomCalc DSL Stave

namespace Keeper
open Wing
variable [Zoom]
variable {ρ : Type}
local notation "V" => (ρ → K)

/-! ## Parameterwise derivatives -/

section
variable [ArcTheory] [FilterTheory] [TransferTheory] [Finite ρ]
variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  {R : Type} [AddCommGroup R] [Module ℝ R] [Reps X R] [RepsCart X R]

variable {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  {T : Type} [AddCommGroup T] [Module ℝ T] [Reps Y T] [RepsCart Y T]

/-- Differentiate just in position, leaving the spectator unchanged. -/
lemma along {b} {F : V × X → Y} (h : UniformZ b F) (d : X) :
    UniformZ b (fun z : V × X => difZ (fun x => F (z.1, x)) z.2 d) := by
  have e : (fun z : V × X => difZ (fun x => F (z.1, x)) z.2 d) =
      (fun z => difZ F z (0, d)) := by
    funext z
    refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
    exact congrArg F (Prod.ext (by simp) rfl)
  rw [e]
  refine ⟨?_, fun x => (h.hol x).hol_difZ_const (.disc ..) _⟩
  exact (h.lifts.difZ_local (fun x _ => ⟨Set.subset_univ _, h.hol x⟩)).comp
    (f := fun z => (z, (0, d))) (.pair .id (.const _)) (fun _ _ => ⟨trivial, trivial⟩)

end

section
variable {X Y R T : Type} [Sub X] [Prices X] [Arcs X] [Arcs Y] [Reps X R] [Reps Y T]

@[elab_without_expected_type]
lemma Slow.uniform {w : ℝ} {x : K → X} (h : Slow w x) {F : X → Y} (u : UniformZ w F) :
    Arc (fun t => F (x t)) :=
  h.use (u.hol _)

lemma fixOffset {r : Gear} {F : K × X → Y} (h : Strip r F) (z : K) :
    UniformZ r.b (fun x => F (z, x)) where
  lifts := LiftsOn.post (f := fun x => (z, x)) (.pair (.const z) .id) h.lifts
  hol x := (h.hol z x).comp (f := fun y => (z, y)) (.pair (.const z) .id)
    (fun _ d => ⟨mem_disc_self, d⟩)

lemma strip_joint {r : Gear} {F : K × V × X → Y} (ok : r.Valid) (h : Strip r F) :
    UniformZ r.b (fun y : V × K × X => F (y.2.1, y.1, y.2.2)) := by
  let g := fun y : V × K × X => (y.2.1, y.1, y.2.2)
  exact {
    lifts := LiftsOn.post (f := g) (.pair (.fst (.snd .id)) (.pair (.fst .id) (.snd (.snd .id)))) h.lifts
    hol x := (h.hol (g x).1 (g x).2).comp (f := g)
      (.pair (.fst (.snd .id)) (.pair (.fst .id) (.snd (.snd .id)))) (fun _ hd =>
      let d := mem_disc.mp hd
      ⟨d.snd.fst.mono ok.offset_le, d.fst.pair d.snd.snd⟩)
  }

end

/-! ## Palettes -/

section
variable [Finite ρ] [ArcTheory] {b W : ℝ} {p : (ρ → K) → Ruling}
variable (s : Standard b p)

include s

lemma inverse [FilterTheory] [TransferTheory] (d : K4) :
    UniformZ b (fun z : State ρ => (p z.1).chart.inverse z.2 d) where
  lifts := by
    unfold Chart.inverse
    apply LiftsOn.sum
    exact fun j _ => (s.chart.share j).lifts.smul (along (s.chart.back j) d).lifts
  hol x := by
    unfold Chart.inverse
    apply Hol.sum
    exact fun j _ => ((s.chart.share j).hol x).smul ((along (s.chart.back j) d).hol x)

variable [ChartTheory] {y : K → (ρ → K) × Coord K}

omit [ArcTheory] in
lemma bend (hy : Slow (999 * b) y) :
    Slow (998 * b) (fun t => ((y t).1, (p (y t).1).warp.bend (y t).2)) where
  arc := (hy.mono (by rarith [s.nonneg])).uniform s.wv.bend
  maps := fun _ ht => s.wv.maps_bend (by rarith [s.nonneg]) (y 0) ((hy.high ht).mono (by rarith))

variable [FilterTheory] [TransferTheory]

@[elab_without_expected_type]
lemma scan (hW : W ≤ b) (hy : Slow (999 * b) y)
    (lit : ∀ t ∈ delta, Bright ((p (y t).1).chart.light (y t).2)) :
    Range arc W (fun t => p (y t).1) (fun t => (y t).2) := by
  have small : Slow b y := hy.mono (by rarith [s.nonneg])
  let x := fun t => ((y t).1, (p (y t).1).chart.pos (y t).2)
  have hx : Slow b x :=
    ⟨small.uniform s.cv.embark, fun _ ht => s.cv.maps_embark le_rfl (visible (lit 0 zero_mem_delta))
      ((hy.high ht).mono (by rarith [s.nonneg]))⟩
  have hi d := hx.uniform (inverse s d)
  have bent := bend s hy
  have near := bent.mono (show b ≤ _ by rarith [s.nonneg])
  have slope (z : V × Coord K) : Bank b 0 z (fun v => (p v.1).warp.gSlope v.2) :=
    ⟨s.wv.gSlope.hol z, fun _ _ => (s.wv.rich _).price_gSlope _⟩
  have quiet := (slope _).quiet (q' := W) bent (by rarith [s.nonneg]) (by rarith [s.nonneg, hW])
  have plus := Marker.pipe ⟨s.warp.plus.hol, fun _ => (s.warp.legal _).plus _⟩ near
  have minus := Marker.pipe ⟨s.warp.minus.hol, fun _ => (s.warp.legal _).minus _⟩ near
  exact {
    pos d j := (small.uniform (along s.chart.pos d)).apply j
    inv := ⟨fun t => (p (y t).1).chart.inverse (x t).2,
      fun t ht => (s.cv.rich _).inv_pos (positive (lit t ht)),
      fun d j => (hi d).fst.apply j, fun d => (hi d).snd⟩
    stretch := near.uniform s.wv.stretch
    slope := arc_quiet.mpr ⟨bent.arc.snd.snd,
      fun _ ht => (bent.high ht).snd.snd.mono (by rarith [s.nonneg, hW])⟩
    g := near.uniform s.warp.g
    gSlope := quiet
    plus := Or.inr plus
    minus := Or.inr minus
  }

lemma ready_iso (hW : W ≤ b) : Ready (iso (1000 * b)) W p := by
  rintro _ ⟨x, ⟨ha, hm⟩, rfl⟩
  have hx : Slow (1000 * b) x := ⟨ha, hm⟩
  refine ⟨Or.inr (s.padMarker.pipe (hx.mono (by rarith [s.nonneg]))), fun br => ?_⟩
  obtain ⟨a, lit, hy⟩ := follow s hx br
  exact ⟨a, lit, scan s hW hy (fun t ht => (lit t ht).1)⟩

end

/-! ## Solid matrices -/

lemma Bank.det {X : Type} [Sub X] [Prices X] [Arcs X] {n : ℕ}
    {w p} {x : X} {F : X → Matrix (Fin n) (Fin n) K} (b : Bank w p x F) :
    Bank w (n * p) x (fun t => (F t).det) where
  hol := b.hol.detZ
  price _ hd := (b.price _ hd).detZ.mono (by rw [Fintype.card_fin])

section
variable [ArcTheory] {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
variable {w q p lo : ℝ} {x : K → X}

@[elab_without_expected_type]
lemma Bank.firm {F : X → K} (b : Bank w p (x 0) F) (hx : Slow q x)
    (low : Low lo (F (x 0))) (hw : w ≤ q) (hme : lo ≤ p + q - w) :
    arc.Firm 0 (fun t => F (x t)) :=
  (b.clear hx low hw (by rwa [add_zero])).2

@[elab_without_expected_type]
lemma Bank.solid {F : X → M4} (b : Bank w p (x 0) F) (hx : Slow q x)
    (low : Low lo (F (x 0)).det) (hw : w ≤ q) (hme : lo ≤ 4 * p + q - w) :
    Solid arc (fun t => F (x t)) where
  shape j k := ((hx.mono hw).use b.hol).entry j k
  det := b.det.firm hx low hw (by push_cast; exact hme)

end

lemma price_pair {x y : M2} {p q} (hx : Price p x) (hy : Price q y) : Price (p + q) (pair x y) :=
  Price.sum (fun i _ => Price.sum (fun j _ => (hx.entry i j).mul (hy.entry i j)))

lemma hol_pair {X : Type} [Arcs X] {f g : X → M2} {S} (hf : Hol f S) (hg : Hol g S) :
    Hol (fun x => pair (f x) (g x)) S :=
  Hol.sum (fun i _ => Hol.sum (fun j _ => (hf.entryZ i j).mul (hg.entryZ i j)))

/-! ## An isotropic snap -/

variable {r : Gear} {p : (ρ → K) → Ruling} {g : (ρ → K) → K4 → M4} {f : (ρ → K) → Wing K}
variable {v : ρ → K} {a : Coord K} {z : K}

lemma portal_band (hz : z ∈ r.portal) : z ∈ r.band (-1) 1 := by
  by_cases tile : r.tiled
  · rw [Gear.portal, ite_eq_left tile] at hz
    exact atop (by simpa)
  · rw [Gear.band, ite_eq_right tile]
    trivial

namespace Book
variable (b : Book r g f)

include b

lemma pose (lit : (f v).Lit a) (hz : z ∈ r.portal) : (f v).Posed r (g v) z a :=
  (b.rich v).posed (portal_band hz) lit

lemma invPol (lit : (f v).Lit a) (hz : z ∈ r.portal) : Price (-2 * r.b) ((f v).pol z a)⁻¹ := by
  have h := b.pose lit hz
  rw [Matrix.inv_eq_left_inv h.orthonormal]
  exact (h.pol.transposeZ.matMul h.screen).mono (by rarith [b.valid.η_le])

lemma lit_near (lit : (f v).Lit a) {t : V × Coord K} (d : t ∈ disc r.b (v, a)) : (f t.1).Lit t.2 :=
  (b.track le_rfl lit (mem_disc.mp d)).1

lemma cqBank (lit : (f v).Lit a) (hz : z ∈ r.portal) :
    Bank r.b (-3 * r.b) (v, a) (fun x =>
      let P := (f x.1).pol z x.2
      pair (P * P.transpose) ((f x.1).q x.2.1)) where
  hol := by
    have hp := (fixOffset b.qual.pol z).hol (v, a)
    apply hol_pair (hp.matMulZ hp.transposeZ)
    exact (b.qual.q.hol (v, a.1)).comp (f := fun t : V × Coord K => (t.1, t.2.1))
       (Hol.id.fst.pair Hol.id.snd.fst)
      (fun _ d => (mem_disc.mp d).fst.pair (mem_disc.mp d).snd.fst)
  price t d :=
    let l := b.lit_near lit d
    let pose := b.pose l hz
    (price_pair (pose.pol.matMul pose.pol.transposeZ) ((b.rich _).calibration l).q).mono (by rarith)

lemma drift_price (lit : (f v).Lit a) (z) : Price (-2 * r.b) ((f v).drift z a) := by
  have h := b.rich v
  have d : Price (r.pitch - r.b) ((f v).leave z a - a) := by
    simpa [leave] using h.diagram.unskew z a
  rw [h.diagram.drift lit]
  exact (h.motion lit (d.high (by rarith [b.nn, b.valid.lt_pitch])) d).theta.sub_symm.mono (by rarith)

lemma meshBank (lit : (f v).Lit a) :
    Bank r.b (-r.stitch - r.b) (v, a) (fun x => (f x.1).mesh x.2.1) where
  hol := (b.varies.mesh.hol (v, a.1)).comp (f := fun t : V × Coord K => (t.1, t.2.1))
    (Hol.id.fst.pair Hol.id.snd.fst) (fun _ d => (mem_disc.mp d).fst.pair (mem_disc.mp d).snd.fst)
  price _ d := ((b.rich _).mesh (b.lit_near lit d)).mesh

variable [ArcTheory] [Finite ρ]
variable {x : K → (ρ → K) × Coord K}

@[elab_without_expected_type]
lemma focus (hx : Slow (999 * r.b) x) (lit : (f (x 0).1).Lit (x 0).2) (hz : z ∈ r.portal) :
    Focus arc (fun t => f (x t).1) (fun t => (x t).2) z := by
  have nn := b.nn
  have hb : r.b ≤ 999 * r.b := by rarith [nn]
  have small := hx.mono hb
  have pose := b.pose lit hz
  have jac : Bank r.b (-r.b) (x 0) (fun t => (f t.1).jac z t.2) :=
    ⟨(fixOffset b.varies.jac z).hol _, fun _ d => (b.pose (b.lit_near lit d) hz).jac⟩
  have opt : Bank r.b (-r.b) (x 0) (fun t => (f t.1).opt z t.2 0) :=
    ⟨((fixOffset b.varies.opt z).hol _).apply _, fun _ d => (b.pose (b.lit_near lit d) hz).opt.apply _⟩
  have pol : Bank r.b (-r.b) (x 0) (fun t => (f t.1).pol z t.2) :=
    ⟨(fixOffset b.qual.pol z).hol _, fun _ d => (b.pose (b.lit_near lit d) hz).pol⟩
  have cq := pose.cq_low
  rw [pose.inv_eq_pol] at cq
  refine {
    jac := jac.solid hx pose.jac_low hb (by rarith [nn])
    root := opt.firm hx pose.opt_low hb (by rarith [nn])
    w_ := (small.uniform (fixOffset b.qual.w z)).entry
    pol := (small.use pol.hol).entry
    relative := arc_little.mpr ?_
    cq := (b.cqBank lit hz).firm hx cq hb (by rarith [nn])
  }
  intro t ht
  rw [← mul_sub]
  obtain ⟨d, hd, h⟩ := pol.high_sub (hx.high ht) hb
  exact ((b.invPol lit hz).matMul h).high (by rarith [nn, hd])

variable [ChartTheory] [TransferTheory] [FilterTheory]

@[elab_without_expected_type]
lemma snap {W} (hW : W ≤ r.b) (hx : Slow (999 * r.b) x)
    (lit : ∀ t ∈ delta, (f (x t).1).Lit (x t).2) :
    Snap arc r W (fun t => f (x t).1) (fun t => (x t).2) := by
  have nn := b.nn
  have hb : r.b ≤ 999 * r.b := by rarith [nn]
  have l := lit 0 zero_mem_delta
  have small := hx.mono hb
  have launch := small.fst.pair small.snd.fst
  have bent := (bend b.std hx).mono (show r.b ≤ _ by rarith [nn])
  have can := Marker.pipe ⟨b.qual.canvas.hol, fun _ => (b.rich _).aperture.canvas _⟩ small
  have shi := Marker.pipe ⟨b.qual.shine.hol, fun _ => (b.rich _).aperture.shine _⟩ launch
  have off (z : K) : Slow r.b (fun _ => z) := ⟨Arc.const _, fun _ _ => mem_disc_self⟩
  have skew z := small.uniform (fixOffset b.qual.skew z)
  have unskew z := small.uniform (fixOffset b.qual.unskew z)
  have drift z : Bank r.b (-2 * r.b) (x 0) (fun t => (f t.1).drift z t.2) :=
    ⟨(fixOffset b.qual.drift z).hol _, fun _ d => b.drift_price (b.lit_near l d) z⟩
  have quiet z := (drift z).quiet (q' := r.cap) hx hb (by rarith [nn, b.valid.cap_le])
  exact {
    palette := scan b.std hW hx lit
    leg := bent.uniform b.qual.leg
    shine := shi
    canvas := can
    hinge := small.uniform b.qual.hinge
    q := (launch.uniform b.qual.q).entry
    p := (launch.uniform b.qual.p).entry
    theta d := launch.uniform (along b.qual.theta d)
    mesh := (launch.uniform b.varies.mesh).entry
    mesh_det := (b.meshBank l).det.firm hx ((b.rich _).mesh l).det_low hb (by push_cast; rarith [nn])
    fine d := launch.uniform (along b.qual.fine d)
    u z d := (small.fst.pair ((off z).pair small.snd.fst)).uniform (along (strip_joint b.valid b.qual.u) d)
    skew_fst z := (skew z).fst.apply
    skew_snd z := (skew z).snd
    unskew_fst z := (unskew z).fst.apply
    unskew_snd z := (unskew z).snd
    drift := quiet
    pose hz := b.focus hx l hz
  }

end Book

/-! ## Solo -/

namespace Scene
variable {l : (ρ → K) → Stave K} {m : (ρ → K) → Mast}
variable [ArcTheory] [Finite ρ]
variable (d : Scene r g l m)

include d

lemma symbol {x} (br : Bright ((m v).mark x)) :
    Bank r.b (-2 * r.pitch - 3 * r.b) (v, x) (fun t => (l t.1).sail.symbol (g t.1) t.2) where
  hol := (d.freq br).hol.dotZ ((d.stave.nominal_inv.hol _).mulVecZ (d.freq br).hol)
  price t hd :=
    let freq := (d.freq br).price t hd
    (freq.dotZ (((d.nominal _).inv_price _).mulVec freq)).mono (by rarith)

lemma solo_iso [Stave.Theory] [ChartTheory] [TransferTheory] [FilterTheory]
    {W} (hW : W ≤ r.b) : Solo (iso (1000 * r.b)) r W g l m := by
  rintro _ ⟨x, ⟨ha, hm⟩, rfl⟩
  have hx : Slow (1000 * r.b) x := ⟨ha, hm⟩
  have hb : r.b ≤ 1000 * r.b := by rarith [d.nn]
  have small := hx.mono hb
  refine {
    nominal := ((d.book true).nomBank _).solid hx ((d.nominal _).det_low _) hb (by rarith [d.nn])
    mark := (d.mark.pipe small :)
    freq br := (small.use (d.freq br).hol).apply
    symbol br := (d.symbol br).firm hx ((d.sail _).symbol_low (d.flag br)) hb (by rarith [d.nn])
    pad e := Or.inr ((d.book e).std.padMarker.pipe small :)
    see := ?_
  }
  intro e br
  obtain ⟨a, lit, s⟩ := follow (d.book e).std hx br
  exact ⟨a, lit, (d.book e).snap hW s (fun t ht => (lit t ht).1)⟩

end Scene

end Keeper

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs
