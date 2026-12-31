module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Sill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GeoScallopsVisor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.StubsReturn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsPulse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade.Treasury
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Sill gauges

For one active color in ADS `dann`:

* Pane geometry, depths and chords, and the extent of the
  painted (or fully inked) region. Positivity budgets through it.
* Internal and image stability, also along weather motions.
* Partner witnesses (including duplicates).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

open ZoomCalc T.Glide Head Geo DSL Lyre Grade Grade.Therapy Set

variable [Zoom]

theorem connect {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {r} {x y : X} (d : y ∈ disc r x) :
    ∃ z, Arc z ∧ MapsTo z delta (disc r x) ∧ z 0 = x ∧ ∃ v ∈ delta, z v = y := by
  obtain ⟨p, l, q⟩ := d
  have s := (Price.mon (r - p)).smul q
  rw [sub_add_cancel] at s
  refine ⟨_, Arc.line x _, mapsTo_line_disc x s, by simp, mon (p - r), ⟨_, sub_pos.mpr l, .mon _⟩, ?_⟩
  rw [smul_smul, ← mon_add]
  simp

open Rotate.Iso in
theorem turn {z : K} (p : Turn z) : az 0 z = ident := by
  have s := IntK.wave_eq_one p
  rw [KC.wave, mul_div_cancel₀ _ (mul_pos (by norm_num) K.pi_pos).ne'] at s
  rw [← az_zero]
  refine ext ?_ rfl
  simp only [m_az, azMat, show z.cos = 1 by simpa [KC.phase] using congrArg KC.re s,
    show z.sin = 0 by simpa [KC.phase] using congrArg KC.im s, K.cos_zero, K.sin_zero]

theorem buffer {x y : K} (p : 0 < x) (h : Fuzzy x y) :
    x ≤ 1.01 * y := by
  rw [← show K.real 1.01 = 1.01 from by norm_num [map_ofNat]]
  exact h.coeff (h.pos p).le (by norm_num)

theorem buffer' {x : K} (h : Fuzzy 0.95 x) : 0.92 ≤ x := by
  linarith only [buffer (by norm_num) h]

theorem attach {a} {u : Wing K} (s : Fuzzy 0.95 (u.shine a.1)) (c : 0.9 ≤ u.canvas a) :
    Attached u a := by
  constructor
  · intro t ht
    refine (K.real_strictMono ht).le.trans (le_trans ?_ (buffer' s))
    norm_num [map_ofNat]
  · intro t ht
    refine (K.real_strictMono ht).le.trans (le_trans ?_ c)
    norm_num [map_ofNat]

theorem lightness {u : Wing K} {a} (h : Attached u a) :
    0 < u.shine a.1 ∧ 0 < u.canvas a :=
  have p := kpos (by norm_num : (0 : ℝ) < 0.5)
  ⟨p.trans_le (h.1 _ (by norm_num)), p.trans_le (h.2 _ (by norm_num))⟩

theorem turning {x : K} (h : K.smoothTransition x ≠ 0) : 0 < x :=
  lt_of_not_ge fun k => h (K.smoothTransition.zero_of_nonpos k)

variable [Request] [Design] [Forecast] [Camera] [Flute] [E.Size]
variable {i : Issue} {o : Clinic i} {t : Order o} {w : Wallet t}

/-- Static information used on this hue. -/
structure Pack (w : Wallet t) : Prop extends Landing i (exhibit i) where
  early : Wx.Range t.d.t
  late : Wx.Range t.d.r
  suite : i.Suite
  staging : Wx.Staging i.y i.concert i.reel
  traction : Wx.Traction i.y w.coil t.band
  route : Wx.Route i.y w.coil
  span : i.roll.dur t.h = w.coil.ℓ

theorem pack [Pen.Press] [VisorTheory] [Fares] [Travel] [Calendar] [Shell] [Heads]
    {z} (v : t.Valid z) (g : w.Good z) :
    Pack w := by
  have c := g.valid.credible
  have s := g.active.festival.stage
  have l : Landing i (exhibit i) := landing s.outfit c.regular
  have tr := l.flight.traction t.band t.d.k
  exact ⟨l, v.settings.t, v.settings.r, c.suite, s, tr, tr.route, c.receipt.spindle_dur t.h⟩

namespace Pack
open scoped XPay

variable (h : Pack w) {a : Coord K} {l : Launch K}
include h

theorem spindle : i.roll.spindle t.h = w.coil.spindle := h.staging.spindle _

theorem wing : w.wing = w.coil.wing := congrArg (·.wing) h.spindle

theorem pos_eq : w.pos = w.coil.wing.chart.pos := congrArg (·.chart.pos) h.wing

theorem album : (i.reel t.band).Valid := h.staging.outfit.valid _

theorem tuned : w.coil.Tuned := h.traction.tuned

theorem cart (p : w.coil.Wavy a) :
    w.pos a = i.ann.pocketChart (w.coil.pocket a) := by
  rw [h.pos_eq]
  exact (h.route.collision p).pos

theorem depth (p : w.coil.Wavy a) :
    w.depth a = w.coil.depth a := by
  unfold Wallet.depth
  rw [h.cart p]
  exact (h.route.collision p).level

omit h [Flute] in
theorem heel (p : w.coil.Pure l) : w.coil.Wavy (l, 0) :=
  let ⟨_, c, k⟩ := p
  ⟨_, c, k, Price.zero⟩

theorem ladder {r} (m : Wx.Range r) : Wx.Ladder i.y i.ann i.reel r :=
  h.flight.ladder m

theorem plan {r} (m : Wx.Range r) : Wx.Plan i.y i.ann (w.breeze r) :=
  (h.ladder m).plan ⟨t.band, rfl⟩

theorem level_lifts : Lifts w.depth := by
  have g := (h.tuned.chart (h.album.fits t.d.k).fee (Fin 1)).pos
  have lev : Lifts i.ann.level :=
    LiftsOn.mul (.const _) (h.regular.pitch_lifts.sub (.const _))
  have track : Lifts w.pos := by
    rw [h.pos_eq]
    exact LiftsOn.post (f := fun a => ((0 : Fin 1 → K), a)) (.pair (.const _) .id) g.lifts
  exact LiftsOn.post (p := i.ann.level) (f := w.pos) track lev

/-! ### Aperture and crest

Admissibility depends only on sector center: the other
pocket angles in the sector twitch by less than the aperture
uncertainty.
-/

theorem pocket_band (p : w.coil.Wavy a) :
    w.coil.pocket a ∈ i.ann.pocketBand :=
  (h.route.collision p).band

theorem admit_iff {Y} (c : w.coil.Center Y) (p : w.coil.wavy Y a) (r) :
    admits i r (w.pos a) ↔ i.d.Ap i.ann (K.real r) Y := by
  have k : w.coil.Wavy a := ⟨_, c, p⟩
  have short : Price w.coil.fee (w.coil.pocket a 3 - Y) := by
    change Price _ (w.coil.spindle.play a 3 - Y)
    rw [(h.tuned.place c p).play]
    exact ((h.tuned.safe c).short p).2
  have fee : i.y.nextDialPrices.Δ < w.coil.fee :=
    h.min_gap.trans_le (h.inks.monotone (Fin.zero_le t.band))
  rw [h.cart k]
  refine (h.admits_iff (h.pocket_band k)).trans ?_
  exact ⟨fun u => Dial.Ap.perturb u h.delta_pos.le h.delta.low
    ⟨_, fee, short.sub_symm⟩, fun u => u.perturb h.delta_pos.le h.delta.low ⟨_, fee, short⟩⟩

theorem admit (k : w.coil.Wavy a) (r) :
    admits i r (w.pos a) ↔ admits i r (w.pos (a.1, 0)) :=
  let ⟨_, c, p⟩ := k
  (h.admit_iff c p r).trans (h.admit_iff (a := (a.1, 0)) c ⟨p.1, .zero⟩ r).symm

theorem crest (k : w.coil.Pure l) :
    w.depth (l, 0) = w.coil.crest l * w.coil.diam := by
  rw [h.depth (heel k)]
  obtain ⟨Y, c, p⟩ := k
  unfold Coil.depth Coil.crest
  rw [div_mul_cancel₀ _ (show 0 < w.coil.diam from h.pos _).ne', (h.tuned.labels c p).crest,
    (h.tuned.place (a := (l, 0)) c ⟨p, .zero⟩).play,
    (h.tuned.safe c).launch (h.tuned.pattern.labels p)]
  rfl

/-! ### Pane opportunities -/

abbrev bar (i : Issue) := 1e-20 * i.d.Ldiam

theorem lip_bar : 5 * bar i ≤ lip i.y := by
  rw [bar, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ h.lpos.le
  norm_num [map_ofNat]

theorem bar_pos : 0 < bar i := mul_pos (by norm_num) h.lpos

theorem shutter (x) :
    x ∈ w.y.skin.shutter ↔ x ∈ i.area ∧ Fuzzy (bar i) (i.h.level x) :=
  h.suite.fuzzy _ _

theorem open_floor {X} (m : Fuzzy (lip i.y) X) : Fuzzy (bar i) X :=
  m.trans_left (by linarith only [h.bar_pos, h.lip_bar])

theorem taper {x} (m : x ∈ hall i) :
    w.y.kit.cut x = 1 := by
  change K.smoothTransition (i.h.level x / bar i - 2) = _
  apply K.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ h.bar_pos]
  have b := buffer h.lipSize.pos (show Fuzzy _ (i.h.level x) from m.1.1)
  linarith only [b, h.lip_bar, h.bar_pos]

theorem lit_attached (m : Attached w.wing a) : 0 < w.coil.wing.chart.light a := by
  rw [h.wing] at m
  rw [h.tuned.canvas_implies_lit (lightness m).2]
  exact zero_lt_one

theorem lamp (m : Attached w.wing a) : Lamp (i.roll.wing t.h) (w.pos a) :=
  ⟨a, show 0 < w.wing.chart.light a by rw [h.wing]; exact h.lit_attached m, rfl⟩

theorem pane_of (m : Attached w.wing a) (d : Fuzzy (lip i.y) (w.depth a)) : w.Pane a :=
  ⟨m, (h.shutter _).mpr ⟨h.suite.lamp _ _ (h.lamp m), h.open_floor d⟩⟩

theorem wavy (m : w.Pane a) : w.coil.Wavy a :=
  (h.route.light (h.lit_attached m.1)).1

theorem bright (m : w.Pane a) : 0 < w.depth a :=
  ((h.shutter _).mp m.2).2.pos h.bar_pos

theorem canvas (k : w.coil.Wavy a) (s : 0 < w.wing.shine a.1) (d : 0 < w.depth a) :
    w.wing.canvas a = 1 := by
  rw [h.wing] at s ⊢
  rw [h.tuned.lit.canvas k]
  rw [h.tuned.lit.beam k.isPure] at s
  apply Signals.canvas_one h.tuned.taper s
  rw [← h.depth k]
  exact h.traction.hi.trans d.le

theorem coat (k : w.coil.Wavy a) (s : w.painted a.1)
    (d : Fuzzy (lip i.y) (w.depth a)) : w.Pane a := by
  have c := h.canvas k (s.pos (by norm_num)) (d.pos h.lipSize.pos)
  exact h.pane_of (attach s (by rw [c]; norm_num)) d

omit h [Camera] [Flute] [E.Size] in
theorem fetch (i : Issue) : (4 + K.real 1) * i.y.nextDial.W ≤ top i.y := by
  unfold top
  have g : (4 + K.real 1 : K) ≤ K.real (c 42) := by
    have f : (4 + 1 : ℝ) ≤ c 42 := by xpay []
    simpa [map_ofNat] using K.real_strictMono.monotone f
  simpa [Dial.Hdiam, ← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2 : K) ≠ 0)]
    using mul_le_mul_of_nonneg_right g (show 0 < i.y.nextDial.W from mon_pos _).le

theorem admission (p : w.Pane a) :
    w.pos a ∈ bay i ∧ admits i 550 (w.pos a) := by
  have b : w.pos a ∈ Wx.hall i.y i.ann := h.staging.lamp _ _ (h.lamp p.1)
  refine ⟨Fuzzy.of_le ((b.2 1 (by norm_num)).trans ?_), b.1.mono h.delta_pos.le (by norm_num [map_ofNat])⟩
  exact fetch i

theorem hall_of (p : w.Pane a) (d : Fuzzy (lip i.y) (w.depth a)) :
    w.pos a ∈ hall i :=
  ⟨⟨d, Fuzzy.trans_left (h.admission p).1 (le_abs_self _)⟩, (h.admission p).2⟩

omit h in
theorem painted (s : w.Inked l) : w.painted l :=
  s.full.trans_left (by norm_num)

theorem fresh (p : w.Pane a) : w.wing.canvas a = 1 :=
  h.canvas (h.wavy p) (lightness p.1).1 (h.bright p)

theorem glaze (p : w.Pane a) (s : w.painted a.1) (d : w.pos a ∈ hall i) :
    w.y.tint t.h a = 1 := by
  have b : w.y.sprout t.h a.1 = 1 := by
    apply K.smoothTransition.one_of_one_le
    change 1 ≤ 10 * w.wing.shine a.1 - 8
    linarith only [buffer' s]
  have c : w.y.pop t.h a = 1 := by
    apply K.smoothTransition.one_of_one_le
    change 1 ≤ 10 * w.wing.canvas a - 5
    rw [h.fresh p]
    norm_num
  rw [Yard.tint, b, c, one_mul, one_mul]
  exact h.taper d

theorem bright_fade (p : w.Pane a) (s : w.Inked a.1) : w.fade a = 1 := by
  unfold fade gleam
  rw [h.fresh p]
  rw [K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le, one_mul]
  · norm_num
  · linarith only [buffer zero_lt_one s.full]

omit h [Camera] in
theorem match_fade (p : w.fade a ≠ 0) : w.painted a.1 ∧ Attached w.wing a := by
  obtain ⟨s, b⟩ := mul_ne_zero_iff.mp p
  have col : w.painted a.1 := .of_le (by linarith only [turning s])
  exact ⟨col, attach col (by linarith only [turning b])⟩

/-! ### Cartesian reach

The actual chord points here are under the roof: the crest
already fits at this hue's band. This implication is used
with a pane (hence brightness); the conclusion is also good
at band zero.

For coverage in the other direction we start with a Cartesian
sleeve condition on a requested point. Via its seat, this places
the point on a drop. Potential ambiguities in this placement are
settled in the deck argument below.
-/

theorem hot (p : w.Pane a) (s : w.Inked a.1) : w.pos a ∈ t.region := by
  have ad := (h.admit (h.wavy p) _).mpr s.admit
  obtain ⟨z, sight, -⟩ := Sight.exists_of_admit ad
  refine ⟨(h.admission p).1, ad, ⟨z, sight, (h.ladder h.late).nested (Fin.zero_le t.band) ?_⟩,
    Fuzzy.of_le ((neg_nonpos.mpr (h.pos _).le).trans (h.bright p).le)⟩
  rw [h.pos_eq] at sight ⊢
  refine (h.album.propels t.d.k).apex (h.lit_attached p.1) sight ?_
  have l := (by norm_num : (0 : ℝ) < 1).trans_le h.late.1
  exact Lap.change s.upper (by rw [abs_one, mul_one, abs_of_pos (kpos l)]) l

theorem sleeve {x} (m : w.SleeveHere x) : ∃ a, w.pos a = x ∧ w.Drop a := by
  obtain ⟨a, pos, -, canvas, shine, crown⟩ := m.seat
  have e : w.pos a = x := by rw [h.pos_eq]; exact pos
  clear pos
  subst x
  have full : Fuzzy 1 (w.wing.shine a.1) := Fuzzy.of_le (by rw [h.wing]; exact shine.ge)
  have p : w.Pane a := h.pane_of
    (attach (full.trans_left (by norm_num)) (by
      rw [h.wing]
      exact le_trans (by norm_num : (0.9 : K) ≤ 1) canvas.ge)) m.site.1.1
  have k := h.wavy p
  refine ⟨a, rfl, p, ⟨⟨k.isPure, Fuzzy.of_le ?_, Fuzzy.of_le crown.2⟩, full,
    (h.admit k _).mp m.admit⟩, m.site, m.lit⟩
  exact le_trans (by norm_num : (1e-5 : K) ≤ 0.01) crown.1

omit h [Camera] in
theorem range {x} : x ∈ w.y.patch t.h ↔ ∃ a, w.Pane a ∧ w.pos a = x := by
  constructor
  · rintro ⟨_, p, a, m, rfl⟩
    exact ⟨a, ⟨m, p⟩, rfl⟩
  · rintro ⟨a, ⟨m, p⟩, rfl⟩
    exact ⟨.inl rfl, p, a, m, rfl⟩

theorem through {x} (m : w.SleeveHere x) : x ∈ w.y.patch t.h :=
  let ⟨a, e, d⟩ := h.sleeve m
  range.mpr ⟨a, d.pane, e⟩

theorem patch_bay : w.y.patch t.h ⊆ bay i := by
  intro x m
  obtain ⟨a, p, rfl⟩ := range.mp m
  exact (h.admission p).1

theorem halo : w.y.patch t.h ⊆ {x | Campaign.halo i x} := by
  intro x m
  refine Fuzzy.trans_right (h.patch_bay m) ?_
  have p := h.top_pos
  change 0 < 2 * _ at p
  linarith only [p]

omit h [Camera] [Flute] [E.Size] in
theorem connect_trip {s} (g : Wx.Plan i.y i.ann s) {x y} (m : x ∈ Wx.patch i.ann s)
    (d : y ∈ disc (Wx.tiny i.y) x) :
    ∃ z, Wx.Trip i.ann s (fun _ => 0) z ∧ z 0 = x ∧ ∃ v ∈ delta, z v = y := by
  obtain ⟨_, a, q, e, k⟩ := connect d
  exact ⟨_, (g.visits (.const 0 m)).nudge (.const _) a
    (fun _ hv => High.pair (by rw [sub_self]; exact .zero) (q hv)), e, k⟩

theorem shelter : Wx.Shelter i.y i.concert w.y.skin :=
  h.suite.shelter _

theorem closed : WideZ (w.y.patch t.h) := by
  refine ⟨Wx.tiny i.y, ?_⟩
  intro x m y d
  have plan := h.toLanding.plan 0 (Band.last _)
  obtain ⟨z, b, rfl, v, hv, rfl⟩ := connect_trip plan (lit_last h.toLanding (infield (h.patch_bay m))) d
  exact ((h.staging.shows (j := w.y) h.shelter plan b t.h).patch hv).mpr m

theorem lit_iff (p : w.coil.Wavy a) {r} (b : Wx.Range r) :
    w.pos a ∈ lit i (exhibit i) r t.band ↔
      w.coil.pocket a ∈ (w.breeze r).zone := by
  rw [h.cart p]
  exact (h.plan b).patch (h.pocket_band p)

/-! ### Deck partners -/

/-- Invariant depth and angle under stationary slides. -/
structure Same (a b : Coord K) : Prop where
  first : w.coil.Wavy a
  second : w.coil.Wavy b
  level : w.coil.pocket a 2 = w.coil.pocket b 2
  angle : w.coil.pocket a 3 = w.coil.pocket b 3

section

variable {b : Coord K}

theorem same_depth (s : Same (w := w) a b) : w.depth a = w.depth b := by
  rw [h.depth s.first, h.depth s.second]
  exact s.level

theorem same_admit (s : Same (w := w) a b) (r) :
    admits i r (w.pos a) ↔ admits i r (w.pos b) := by
  rw [h.cart s.first, h.cart s.second,
    h.admits_iff (h.pocket_band s.first), h.admits_iff (h.pocket_band s.second)]
  unfold Grade.Studio.ap
  rw [s.angle]

theorem same_drop (s : Same (w := w) a b)
    (e : w.Pane a ↔ w.Pane b) (f : w.Inked a.1 ↔ w.Inked b.1) :
    w.Drop a ↔ w.Drop b := by
  have g : w.pos a ∈ hall i ↔ w.pos b ∈ hall i :=
    and_congr (iff_of_eq (congrArg (· ∈ _) (h.same_depth s))) (h.same_admit s 550)
  have l : w.pos a ∈ lit i (exhibit i) t.d.t t.band ↔
      w.pos b ∈ lit i (exhibit i) t.d.t t.band := by
    rw [h.lit_iff s.first h.early, h.lit_iff s.second h.early]
    change _ ∈ _ ∧ Wx.openZone _ _ _ _ _ ↔ _ ∈ _ ∧ Wx.openZone _ _ _ _ _
    rw [s.level, s.angle]
  exact ⟨fun p => ⟨e.mp p.pane, f.mp p.inked, g.mp p.hall, l.mp p.lit⟩,
    fun p => ⟨e.mpr p.pane, f.mpr p.inked, g.mpr p.hall, l.mpr p.lit⟩⟩

omit [Flute] h in
theorem same_of {r q} (k : w.coil.Wavy a) (m : w.coil.Roll r q a b) :
    Same (w := w) a b := by
  refine ⟨k, m.wavy, ?_, ?_⟩
  all_goals
    change w.coil.spindle.play a _ = w.coil.spindle.play b _
    simp [m.play, T.Glide.slide]

theorem roll_jac {r q} (m : w.coil.Roll r q a b) :
    w.J b = (w.coil.az r q).m * w.J a := by
  have e : w.J = Wx.chartJac w.coil := by
    unfold Wx.chartJac
    rw [← h.pos_eq]
    rfl
  rw [e]
  ext j k
  exact congrFun (m.dif_pos (Wing.unit k)) j

theorem pane_iff {r q} (m : w.coil.LongRoll a b)
    (n : w.coil.Wavy a → w.coil.Roll r q a b) :
    w.Pane a ↔ w.Pane b := by
  have e : Attached w.wing a ↔ Attached w.wing b := by
    unfold Attached
    rw [h.wing, m.canvas, m.shine]
  by_cases v : Attached w.wing a
  · have k := n (h.route.light (h.lit_attached v)).1
    have pos : w.pos b = (w.coil.az r q).pos (w.pos a) := by rw [h.pos_eq]; exact k.pos
    refine and_congr e ?_
    rw [pos]
    exact (h.suite.az_shutter ..).symm
  · exact iff_of_false (fun p => v p.1) (fun p => v (e.mpr p.1))

end

theorem partner_of (a : w.coil.Pure l) {k r q}
    (m : ∀ v, w.coil.LongRoll (l, v) (k, v))
    (n : ∀ v, w.coil.Wavy (l, v) → w.coil.Roll r q (l, v) (k, v)) :
    w.Partners (w.coil.az r q) l k := by
  have s : w.wing.shine l = w.wing.shine k := by rw [h.wing]; exact (m 0).shine.symm
  have pane v := h.pane_iff (m v) (n v)
  have roll v (p : w.Pane (l, v)) := n v (h.wavy p)
  have same v p := same_of (h.wavy p) (roll v p)
  have size v p := h.same_depth (same v p)
  have ink : w.Inked l ↔ w.Inked k := by
    have cr : w.coil.crest k = w.coil.crest l := congrArg (· / _) (m 0).crest
    have ad := h.same_admit (same_of (heel a) (n 0 (heel a))) t.d.a
    exact ⟨fun p => ⟨⟨(m 0).pure, cr.symm ▸ p.lower, cr.symm ▸ p.upper⟩, s ▸ p.full, ad.mp p.admit⟩,
      fun p => ⟨⟨a, cr ▸ p.lower, cr ▸ p.upper⟩, s.symm ▸ p.full, ad.mpr p.admit⟩⟩
  refine ⟨?_, ?_, pane, s, ink, ?_, ?_, ?_, ?_, fun p => h.roll_jac (roll _ p),
    fun p => size _ p, ?_, ?_⟩
  · intro v
    exact ⟨fun d => (h.same_drop (same v d.pane) (pane _) ink).mp d,
      fun d => (h.same_drop (same v ((pane _).mpr d.pane)) (pane _) ink).mpr d⟩
  · intro v
    have e : w.painted l ↔ w.painted k := by unfold Wallet.painted; rw [s]
    exact ⟨fun d => ⟨(pane _).mp d.pane, e.mp d.painted, size _ d.pane ▸ d.floor⟩,
      fun d => ⟨(pane _).mpr d.pane, e.mpr d.painted, (size _ ((pane _).mpr d.pane)).symm ▸ d.floor⟩⟩
  · intro v _; rw [warp, h.wing]; exact (m v).slope.symm
  · intro v; rw [warp, h.wing]; exact (m v).g.symm
  · intro v; rw [h.wing]; exact (m v).leg.symm
  · intro v p; rw [h.pos_eq]; exact (roll _ p).pos
  · intro v p; rw [h.wing]; exact ((roll _ p).pol 0).symm
  · intro v p; rw [h.wing]; exact ((roll _ p).w 0).symm

section
variable [Geo.Return]

theorem roll (p : w.Pane a) (r q) :
    w.Partners (w.coil.az r q) a.1 (w.coil.moveLabel a.1 r q) :=
  h.partner_of (h.wavy p).isPure
    (fun v => h.tuned.roll_long (a := (a.1, v)) (h.wavy p).isPure r q)
    (fun _ d => h.tuned.roll d r q)

omit h [Geo.Return] [Flute] in
theorem az (r q) :
    w.coil.az r q = Rotate.Iso.az (r * i.ann.pocketUnit * i.ann.red) (q * i.ann.pocketUnit/3) := by
  simp [Coil.az, show w.coil.rev = false from rfl]; rfl

theorem slide (p : w.Pane a) (r q) :
    w.Partners (.az r q) a.1 (Wallet.slide i r q t.h a.1) := by
  have m := h.roll p (i.drift r q).1 (i.drift r q).2
  rw [az] at m
  unfold Coil.moveLabel at m
  rw [← h.spindle] at m
  have pu : i.ann.pocketUnit ≠ 0 := h.regular.pocketUnit_pos.ne'
  have red : i.ann.red ≠ 0 := h.regular.red_pos.ne'
  simp only [div_mul_cancel₀ _ pu, div_mul_cancel₀ _ red,
    mul_div_cancel_right₀ _ (by norm_num : (3 : K) ≠ 0)] at m
  exact m

theorem duplicate {b} (p : w.Pane a) (u : w.Pane b) (e : w.pos a = w.pos b) :
    a.2 = b.2 ∧ w.Partners .ident a.1 b.1 := by
  rw [h.pos_eq] at e
  obtain ⟨z, k, rfl⟩ := h.tuned.duplicate (h.lit_attached p.1) (h.lit_attached u.1) e.symm
  have m := h.roll p 0 z
  rw [az, zero_mul, zero_mul, turn (z := z * i.ann.pocketUnit/3) k] at m
  exact ⟨rfl, m⟩

theorem drop (p : w.Pane a) (m : w.SleeveHere (w.pos a)) : w.Drop a := by
  obtain ⟨b, e, d⟩ := h.sleeve m
  exact ⟨p, (h.duplicate d.pane p e).2.inked.mp d.inked, m.site, m.lit⟩

end

/-! ### Flares -/

abbrev gauge (w : Wallet t) := (w.breeze t.d.t).toGauge

theorem legit {r} (q : Wx.Range r) (p : w.coil.Wavy a)
    (m : w.pos a ∈ lit i (exhibit i) r t.band) :
    Wx.Legit i.y (gauge w) (w.coil.depth a) :=
  (h.plan q).legit ((h.lit_iff p q).mp m)

theorem seed {r} (q : Wx.Range r) (p : w.coil.Wavy a)
    (m : w.pos a ∈ lit i (exhibit i) r t.band) (σ) :
    w.Trail (fun _ => σ) (fun _ => a) := by
  refine ⟨.const _, ?_, h.legit q p m, (Wx.Fair.const σ).probe_const trivial⟩
  obtain ⟨Y, c, u⟩ := p
  exact ⟨Y, c, fun _ _ => u⟩

theorem large (d : w.pos a ∈ hall i) :
    Size (Wx.kappa i.y (w.depth a)) (w.depth a) :=
  h.toRanges.level d.1

theorem flare (p : w.Drop a) : w.Flare a := by
  have pos := h.bright p.pane
  have k := h.wavy p.pane
  refine ⟨h.glaze p.pane (painted p.inked) p.hall, pos, p.hall, ?_,
    h.bright_fade p.pane p.inked, h.seed h.early k p.lit⟩
  rw [warp, h.wing]
  have depth : Wx.depth w.coil a.1 (w.coil.wing.warp.slope a) = w.depth a := by
    rw [h.depth k]
    exact congrArg w.coil.depth (Prod.ext rfl (h.tuned.warp_legal.aff_slope a.1 a.2))
  refine ⟨p.inked.toCrown, (h.route.collision k).slope, depth.symm ▸ pos, ?_⟩
  rw [depth]
  refine (h.large p.hall).exactp.low.mono ?_
  rw [h.depth k]
  exact (h.ladder h.early).kappa ((h.lit_iff k h.early).mp p.lit)

/-! ### Probe room

To perturb a Trail we must also perturb its pocket probe,
including the fine depth width. For this use an auxiliary,
much narrower lens through the perturbation.
-/

abbrev breeze0 (w : Wallet t) := Wx.scope i.y (gauge w) Set.univ

def narrow (i : Issue) : Wx.Gauge :=
  ⟨broad i.y, broad i.y, 2 * broad i.y, False⟩

theorem gap : w.coil.fee < (gauge w).ang :=
  (h.stretch t.band).trans (h.hazy _)

omit h [Camera] [Flute] [E.Size] in
theorem large_room (i : Issue) :
    0 < Wx.extra i.y ∧ Wx.extra i.y ≤ broad i.y ∧ 10 * (2 * broad i.y) ≤ room i.y := by
  have e : broad i.y = 10 * (i.y.f * db i.menu) := rfl
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;> xpay i.y.pos []

theorem broad_pos : 0 < broad i.y :=
  mul_pos (by norm_num) (h.ink'_pos.trans_le (h.ink_max _))

theorem broad_k (x) : Wx.kappa i.y x ≤ broad i.y :=
  (Wx.kappa_le ..).trans (by
    have e := h.broad_pos
    unfold broad at *
    linarith only [e])

theorem broad_ang : (gauge w).ang ≤ broad i.y :=
  (le_add_of_nonneg_right (h.ink'_pos.trans_le (h.ink_max _)).le).trans (h.broad_fog _)

theorem broad_width (p j) : (breeze0 w).width p j ≤ broad i.y := by
  have tim : (gauge w).time ≤ broad i.y := (h.fogT _).trans h.broad_ang
  fin_cases j
  · exact tim
  · exact tim
  · exact add_le_add le_rfl (show Wx.kappa i.y (p 2) / 2 ≤ i.y.nextDialPrices.δ from by
      linarith only [Wx.kappa_le i.y (p 2)]) |>.trans (h.broad_fog t.band)
  · exact h.broad_ang

theorem tight : w.coil.fee < (narrow i).ang :=
  (h.gap.trans_le h.broad_ang).trans (by
    change _ < 2 * _
    linarith only [h.broad_pos])

theorem narrow_const (p : w.coil.Wavy a) :
    Wx.Lens i.y w.coil (narrow i) (fun _ => a) where
  arc := .const _
  sector := let ⟨_, c, k⟩ := p; ⟨_, c, fun _ _ => k⟩
  lower := (large_room i).2.1
  width := by
    change broad i.y + _ ≤ 2 * broad i.y
    linarith only [(large_room i).2.1]
  upper := by
    change _ ≤ 2 * broad i.y
    linarith only [h.broad_ang, h.gap, (large_room i).2.1]
  line _ _ := mem_box_self
  slide := ⟨.const _, fun _ => by simp only [Function.comp_apply, sub_self]; exact .zero⟩

theorem narrow_line (p : w.coil.Wavy a) {b}
    (d : b ∈ disc (room i.y) a) :
    ∃ z, Wx.Lens i.y w.coil (narrow i) z ∧ z 0 = a ∧ ∃ v ∈ delta, z v = b :=
  let ⟨z, c, m, e, r⟩ := connect d
  ⟨z, (h.route.see (h.narrow_const p)).nudge c
    (fun _ hv => High.mono (m hv) (large_room i).2.2), e, r⟩

theorem pocket_room (p : w.coil.Wavy a) {b} (d : b ∈ disc (room i.y) a) :
    High (broad i.y) (w.coil.pocket b - w.coil.pocket a) := by
  obtain ⟨z, k, rfl, v, hv, rfl⟩ := h.narrow_line p d
  refine high_pi_iff.mpr fun j => High.mono ((h.route.see k).box hv j) ?_
  have n : broad i.y ≤ (narrow i).ang := by
    change _ ≤ 2 * broad i.y
    linarith only [h.broad_pos]
  fin_cases j
  · exact le_rfl
  · exact le_rfl
  · exact n.trans (le_add_of_nonneg_left (h.ink_pos t.band).le)
  · exact n

variable {A : K → Sky} {x : K → Coord K} {v τ : K}

omit h [Flute] in
theorem wave (s : w.Trail A x) (d : v ∈ delta) : w.coil.Wavy (x v) :=
  let ⟨_, c, k⟩ := s.sector
  ⟨_, c, k d⟩

omit h [Flute] in
theorem width_eq {p q} (e : Wx.kappa i.y (p 2) = Wx.kappa i.y (q 2)) :
    (breeze0 w).width p = (breeze0 w).width q := by
  simp [Wx.Scope.width, breeze0, Wx.scope, e]

theorem nudge (s : w.Trail A x) {z} (c : Arc z)
    (d : ∀ v ∈ delta, z v ∈ disc (room i.y) (x v)) :
    w.Trail A z := by
  have r : 10 * (gauge w).ang ≤ room i.y :=
    le_trans (by linarith only [h.broad_ang, h.broad_pos]) (large_room i).2.2
  have l := (h.route.view s).nudge c (fun _ m => High.mono (d _ m) r)
  have b v m := h.pocket_room (wave s m) (d v m)
  have k := Wx.kappa_congr i.y (((b _ zero_mem_delta).apply 2).mono (h.broad_k _))
  refine ⟨c, l.sector, ⟨s.legit.lower, s.legit.width, ?_⟩, s.probe.fair,
    (h.route.see l).pocket, trivial, ?_⟩
  · change Wx.kappa i.y (w.coil.pocket (z 0) 2) / 2 + _ ≤ _
    rw [k]
    exact s.legit.kappa
  · let fee := (breeze0 w).width (w.coil.pocket (x 0))
    have j v m : w.coil.pocket (z v) ∈ box fee (w.coil.pocket (x v)) :=
      fun _ => High.mono ((b v m).apply _) (h.broad_width _ _)
    intro v m
    change _ ∈ box ((breeze0 w).width (w.coil.pocket (z 0))) (w.coil.pocket (z 0))
    rw [width_eq k, box_eq (j 0 zero_mem_delta)]
    exact box_subset (s.probe.move m) (j v m)

/-! ### Persistence of ink

On any relevant lens motion: use slipstream stability for the
crest, angular stability in the sector, and drift of the marker
itself.
-/

variable {g : Wx.Gauge}

theorem shine (s : Wx.Lens i.y w.coil g x) (m : v ∈ delta) {b} (f : Low 0 b) :
    Fuzzy b (w.wing.shine (x v).1) ↔ Fuzzy b (w.wing.shine (x 0).1) := by
  have d := (h.route.see s).shine.delta m
  rw [h.wing]
  exact ⟨fun p => p.perturb_right f d.sub_symm, fun p => p.perturb_right f d⟩

theorem paint (s : Wx.Lens i.y w.coil g x) (m : v ∈ delta) :
    w.painted (x v).1 ↔ w.painted (x 0).1 :=
  h.shine s m (by
    rw [← show K.real 0.95 = 0.95 from by norm_num [map_ofNat]]
    exact (ExactPrice.real (by norm_num)).low)

theorem ink (s : Wx.Lens i.y w.coil g x) (fee : w.coil.fee < g.ang) (m : v ∈ delta) :
    w.Inked (x v).1 ↔ w.Inked (x 0).1 := by
  have sl : Wx.Slipstream w.coil g (fun _ => 0) (fun u => (x u).1) :=
    ⟨.const _, s.arc.fst, s.line⟩
  have cr := h.route.crown sl fee (r := K.real t.d.r) m
  have sh := h.shine s m ExactPrice.one.low
  obtain ⟨Y, c, k⟩ := s.sector
  have a u mu := h.admit_iff c (a := ((x u).1, 0)) ⟨(k u mu).1, .zero⟩ t.d.a
  have ad := (a _ m).trans (a _ zero_mem_delta).symm
  exact ⟨fun p => ⟨cr.mp p.toCrown, sh.mp p.full, ad.mp p.admit⟩,
    fun p => ⟨cr.mpr p.toCrown, sh.mpr p.full, ad.mpr p.admit⟩⟩

theorem visible (m : w.Pane a) {b} (d : b ∈ disc (room i.y) a) :
    w.Inked a.1 ↔ w.Inked b.1 :=
  let ⟨_, k, e, _, p, f⟩ := h.narrow_line (h.wavy m) d
  e ▸ f ▸ (h.ink k h.tight p).symm

/-! ### Trail depth and lit tests

Depth drifts at strictly higher price than its kappa. From the
hall (in particular above the hall floor), this means fuzzy
stability. And on such motions we can test the necessary lit zone
at any one point — the probe shape is already right for the
zone because the kappa doesn't change.
-/

theorem view (s : w.Trail A x) : Wx.View i.y w.coil (gauge w) A x :=
  h.route.view s

theorem trip {r} (q : Wx.Range r) (s : w.Trail A x) (m : v ∈ delta)
    (p : w.pos (x v) ∈ lit i (exhibit i) r t.band) :
    Wx.Trip i.ann (w.breeze r) A (w.pos ∘ x) := by
  have visit := (h.lit_iff (wave s m) q).mp p
  refine ⟨_, ⟨s.probe.fair, s.probe.arc, (h.plan q).stay visit ?_, s.probe.move⟩,
    fun _ b => h.cart (wave s b)⟩
  change _ ∈ box ((breeze0 w).width _) _
  rw [width_eq (p := w.coil.pocket (x v)) (q := w.coil.pocket (x 0)) ((h.view s).kappa m)]
  exact (box_eq (s.probe.move m)).ge mem_box_self

theorem path (s : w.Trail A x) : Arc (w.depth ∘ x) :=
  (s.probe.arc.apply 2).congr fun _ m => (h.depth (wave s m)).symm

theorem drift (s : w.Trail A x) (m : v ∈ delta) :
    High (Wx.kappa i.y (w.depth (x 0))) (w.depth (x v) - w.depth (x 0)) := by
  rw [h.depth (wave s m), h.depth (wave s zero_mem_delta)]
  refine High.mono (s.probe.move m 2) ?_
  let rate := Wx.kappa i.y (w.coil.depth (x 0))
  change rate ≤ (gauge w).ang + rate / 2
  have good : rate / 2 + Wx.extra i.y ≤ (gauge w).ang := s.legit.kappa
  linarith only [good, (large_room i).1]

theorem track (s : w.Trail A x) (e : τ ∈ delta) (d : w.pos (x τ) ∈ hall i) (m : v ∈ delta) :
    Fuzzy (w.depth (x τ)) (w.depth (x v)) := by
  refine ((h.large d).sway ?_).2
  rw [Wx.kappa_congr _ (h.drift s e), ← sub_sub_sub_cancel_right _ _ (w.depth (x 0))]
  exact (h.drift s m).sub (h.drift s e)

theorem stays (s : w.Trail A x) (m : ∃ v ∈ delta, w.Drop (x v)) :
    w.Staying A x := by
  obtain ⟨τ, e, p⟩ := m
  have tr := h.trip h.early s e p.lit
  refine ⟨?_, tr, h.nudge s⟩
  intro v m
  have ink := (h.ink (h.view s).lens h.gap m).mpr ((h.ink (h.view s).lens h.gap e).mp p.inked)
  have d := p.hall.1.1.trans (h.track s e p.hall m)
  have pane := h.coat (wave s m) (painted ink) d
  exact ⟨pane, ink, h.hall_of pane d, ((h.plan h.early).visits tr).patch m⟩

theorem stableDrop (p : w.Drop a) : disc (room i.y) a ⊆ {b | w.Drop b} := by
  intro b d
  obtain ⟨z, c, r, e, v, m, rfl⟩ := connect d
  have s := h.nudge ((h.flare p).seed 0) c (fun _ n => r n)
  exact (h.stays s ⟨0, zero_mem_delta, e.symm ▸ p⟩).all m

theorem rails [Geo.Return] : w.Rails where
  traction := h.traction
  staging := h.staging
  halo := h.halo
  closed := h.closed
  taper _ := h.taper
  flare := h.flare
  hot := h.hot
  glaze p s := h.glaze p (painted s)
  slide := h.slide
  duplicate := h.duplicate
  through := h.through
  drop := h.drop
  fade d m := h.pane_of (match_fade d).2 m.1.1
  stable := h.stableDrop
  visible p _ := h.visible p
  stays := h.stays
  level := h.level_lifts

/-! ### Cabin diameter, boundaries -/

theorem gauge_dia : Size (2 * ink' i.y 0) w.dia := by
  have m := h.size (Grade.Studio.second _)
  rw [Grade.ink, Grade.Studio.scale_second] at m
  exact m

theorem tiny_gap : 2 * ink' i.y 0 < 2 * i.y.nextDialPrices.δ := by
  have m := h.stretch (Grade.Studio.second _)
  rw [Grade.ink, Grade.Studio.scale_second] at m
  exact mul_lt_mul_of_pos_left (m.trans_le (h.ink_max _)) (by norm_num)

theorem diameter : 0 < w.dia ∧ Low (2 * i.y.nextDialPrices.δ) w.dia :=
  ⟨h.gauge_dia.pos, h.gauge_dia.exactp.low.mono h.tiny_gap.le⟩

theorem cabin_room : lip i.y ≤ 2 * w.dia := by
  have m := h.lipSize.less h.gauge_dia h.tiny_gap
  linarith only [m, h.diameter.1]

theorem cliff : 3 * w.dia < 1e-6 * ((exhibit i).p 0).diam := by
  have m := (h.gauge_dia.scale (by norm_num : 0 < (3 : ℝ))).less
    ((h.size 0).scale (by norm_num : 0 < (1e-6 : ℝ)))
    (mul_lt_mul_of_pos_left (h.stretch 0) (by norm_num))
  rw [map_ofNat, show K.real 1e-6 = 1e-6 by norm_num [map_ofNat]] at m
  exact m

theorem thresholds_of {l u : ℝ} {d : K} (p : 0 < l) (m : l < u) (q : 0 < d)
    (e : 3 * w.dia ≤ K.real l * d) :
    w.Thresholds (K.real l * d) (K.real u * d) := by
  refine ⟨e, ?_, mul_lt_mul_of_pos_right (K.real_strictMono m) q, ?_⟩
  · exact (Fuzzy.of_le (by linarith only [e, h.diameter.1])).low h.diameter.1.le h.diameter.2
  · refine ⟨_, div_pos (sub_pos.mpr m) (p.trans m), ?_⟩
    rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ (p.trans m).ne', map_sub, sub_mul]

theorem thresholds {lo hi} (f : Floors i (exhibit i) lo hi) :
    w.Thresholds lo hi := by
  rcases f with ⟨rfl, rfl⟩ | ⟨l, u, p, m, -, rfl, rfl⟩
  · exact h.thresholds_of (by norm_num) (by norm_num) (h.pos 0)
      (h.cliff.le.trans (mul_le_mul_of_nonneg_right (by norm_num [map_ofNat]) (h.pos 0).le))
  · refine h.thresholds_of ((by norm_num : (0 : ℝ) < 3).trans_le p) m h.diameter.1
      (mul_le_mul_of_nonneg_right ?_ h.diameter.1.le)
    simpa [map_ofNat] using K.real_strictMono.monotone p

theorem curtain (d : w.high a) : w.curtain a = 1 := by
  have p := h.diameter.1
  apply K.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity)]
  linarith only [p, buffer (by positivity) d]

theorem adhere (p : w.Pane a) (s : w.Inked a.1) (d : w.high a) :
    w.Cabin a :=
  ⟨p, painted s, d.trans_left (by linarith only [h.diameter.1])⟩

theorem shelter_fade (d : w.fade a * w.curtain a ≠ 0) :
    w.Cabin a := by
  obtain ⟨b, c⟩ := mul_ne_zero_iff.mp d
  have p := h.diameter.1
  have steep : Fuzzy (2 * w.dia) (w.depth a) := by
    have m := turning c
    rw [lt_div_iff₀ (by positivity), zero_mul, sub_pos] at m
    exact .of_le m.le
  exact ⟨h.pane_of (match_fade b).2 (steep.trans_left h.cabin_room), (match_fade b).1, steep⟩

theorem cabin (k : w.coil.Wavy a) (p : w.painted a.1) (d : Fuzzy (2 * w.dia) (w.depth a)) :
    w.Cabin a :=
  ⟨h.coat k p (d.trans_left h.cabin_room), p, d⟩

theorem cabin_hall (p : w.Cabin a) : w.pos a ∈ hall i :=
  h.hall_of p.pane (p.floor.trans_left h.cabin_room)

theorem crown (p : w.painted l) : Wx.Crown w.coil 4 l :=
  h.route.shine (by rw [← h.wing]; exact p.pos (by norm_num))

theorem edge_eq : w.edge = w.coil.d.χ * w.coil.ℓ :=
  congrArg (i.d.χ * ·) h.span

theorem edge : 0 < w.edge := by
  rw [h.edge_eq]
  exact mul_pos h.tuned.pattern.χ_pos h.tuned.pattern.ℓ_pos

theorem edge_high {e} (p : |e| ≤ w.edge) : High w.coil.fee e := by
  refine High.of_abs_le ?_ (p.trans (le_abs_self _))
  rw [h.edge_eq]
  have k := h.tuned.pattern
  exact ⟨_, lt_add_of_pos_left _ k.buffer_pos, k.χ.price.mul k.length.price⟩

/-! ### Long band

Here the cabin floor clears the roofs of all thinner bands.
The same is true at any crest in the crown range, whether painted
or not. Thus we can always run suitable label motion through
the hinge.
-/

variable (lo : t.band = 0)
include lo

theorem cross {r} (q : Wx.Range r) {b}
    (d : Fuzzy (2 * w.dia) (i.h.level b)) (m : b ∈ bay i) :
    b ∈ lit i (exhibit i) r t.band := by
  refine ((h.ladder q).patch ..).mpr ⟨infield m, ?_⟩
  rintro j e ⟨z, -, u⟩
  rw [lo] at e
  have ej : j = Grade.Studio.second _ :=
    Band.scale_strict.injective (e.trans (Grade.Studio.scale_second _).symm)
  subst j
  have up : i.h.level b ≤ 1.21 * w.dia := (h.ladder q).upper u
  have p := h.diameter.1
  linarith only [buffer (by positivity) d, p, up]

theorem clear {r} (q : Wx.Range r) (p : w.Cabin a) :
    w.pos a ∈ lit i (exhibit i) r t.band :=
  h.cross lo q p.floor (h.admission p.pane).1

theorem heel_entry (m : Wx.Crown w.coil 4 l) :
    Fuzzy (2 * w.dia) (w.depth (l, 0)) ∧ Wx.Legit i.y (gauge w) (w.coil.depth (l, 0)) := by
  have k := heel m.pure
  have depth : w.depth (l, 0) = w.coil.crest l * ((exhibit i).p 0).diam := by
    rw [h.crest m.pure]
    congr 1
    exact congrArg (fun j => ((exhibit i).p j).diam) lo
  have p : 0 < ((exhibit i).p 0).diam := h.pos _
  have d : Fuzzy (2 * w.dia) (w.depth (l, 0)) := by
    rw [depth]
    exact (m.lower.mul_right p.le).trans_left (by
      linarith only [p, h.cliff, h.diameter.1])
  refine ⟨d, h.legit h.early k (h.cross lo h.early d ?_)⟩
  change Fuzzy |w.depth (l, 0)| (top i.y)
  rw [abs_of_pos (d.pos (mul_pos (by norm_num) h.diameter.1)), depth]
  refine (m.upper.mul_right p.le).trans_right ?_
  have e := mul_le_mul_of_nonneg_right (show (4 : K) ≤ 4 + K.real 1 by norm_num) p.le
  exact e.trans (by rw [h.first]; exact fetch i)

theorem center (p : w.painted l) : w.Cabin (l, 0) :=
  h.cabin (heel (h.crown p).pure) p (h.heel_entry lo (h.crown p)).1

theorem slip {L} (s : w.Slipstream A L) (m : ∃ v ∈ delta, w.painted (L v)) :
    w.Trail A (fun v => (L v, 0)) ∧ ∀ v ∈ delta, w.painted (L v) := by
  obtain ⟨v, e, p⟩ := m
  have k := (h.route.crown s h.gap e).mp (h.crown p)
  have t := h.route.via_edge s k 0 .zero (h.heel_entry lo k).2
  refine ⟨t, fun _ m => ?_⟩
  have r := (h.view t).lens
  exact (h.paint r m).mpr ((h.paint r e).mp p)

theorem place (p : w.Cabin a) : w.Place a := by
  have m := h.cabin_hall p
  have z := h.clear lo h.early p
  exact ⟨h.glaze p.pane p.painted m, h.bright p.pane, m, h.seed h.early (h.wavy p.pane) z,
    fun k => ⟨p.pane, k, m, z⟩, h.curtain⟩

theorem carry (s : w.Trail A x) (m : ∃ v ∈ delta, w.Cabin (x v)) :
    w.Carries A x := by
  obtain ⟨τ, r, p⟩ := m
  have self := h.view s
  have all v (d : v ∈ delta) : w.Cabin (x v) :=
    h.cabin (wave s d) ((h.paint self.lens d).mpr ((h.paint self.lens r).mp p.painted))
      (p.floor.trans (h.track s r (h.cabin_hall p) d))
  refine ⟨all _, ⟨h.trip h.early s r (h.clear lo h.early p),
    h.trip h.late s r (h.clear lo h.late p)⟩, h.nudge s, h.ink self.lens h.gap, h.path s, h.drift s, ?_⟩
  intro e small u bound
  have c := all _ zero_mem_delta
  have d := h.depth (h.wavy c.pane)
  obtain ⟨b, f⟩ := self.taxi (h.crown c.painted)
    (d ▸ h.bright c.pane) (h.edge_high small) bound
  have k : w.coil.Wavy (Wx.taxi e u (x 0)) := wave (x := Wx.taxi e u ∘ x) b zero_mem_delta
  rw [← d, ← h.depth k] at f
  exact ⟨b, h.cabin k c.painted (c.floor.trans f), f⟩

theorem steady (p : w.Cabin a) : disc (room i.y) a ⊆ {b | w.Cabin b} := by
  intro b d
  obtain ⟨z, c, r, e, v, m, rfl⟩ := connect d
  have s := h.nudge ((h.place lo p).seed 0) c (fun _ n => r n)
  exact (h.carry lo s ⟨0, zero_mem_delta, e.symm ▸ p⟩).all m

theorem wider (j) : Wx.Wider (gauge w) (Wx.activeGauge i.y j) := by
  refine ⟨le_rfl, le_rfl, ?_, id⟩
  have m : t.band.scope ≤ j.scope := by
    rw [lo]
    exact Band.scope_strict.monotone (Fin.zero_le _)
  exact mul_le_mul_of_nonneg_left (add_le_add m le_rfl) h.freq.le

theorem enter {j y} (s : Wx.Trip i.ann
      (Wx.activeScope i.y ((exhibit i).down t.d.r) j) A y)
    (m : τ ∈ delta) (p : w.Cabin a) (e : y τ = w.pos a) :
    ∃ b, w.Trail A b ∧ b τ = a ∧ EqOn y (w.pos ∘ b) delta := by
  have k := h.wavy p.pane
  have band := h.pocket_band k
  obtain ⟨q, c, r, f⟩ := (((h.ladder h.late).plan ⟨j, rfl⟩).visits s).through m band (e.trans (h.cart k))
  have c' : Wx.Probe w.coil.b (breeze0 w) A q := c.mono (h.wider lo j) rfl trivial
  obtain ⟨b, t, g, u⟩ := h.route.enter c' m (by rw [r]; exact band) k
    (by rw [r]; rfl) (by rw [r]; exact h.legit h.late k (h.clear lo h.late p))
  exact ⟨b, t, g, fun _ d => (f d).trans ((h.cart (wave t d)).trans (u _ d)).symm⟩

theorem clopen : WideZ (w.pos '' {a | w.Cabin a ∧ w.Inked a.1}) := by
  refine ⟨Wx.tiny i.y, ?_⟩
  rintro _ ⟨a, ⟨c, n⟩, rfl⟩ y d
  obtain ⟨z, t, e, v, m, rfl⟩ := connect_trip (h.plan h.late) (h.clear lo h.late c) d
  obtain ⟨b, x, rfl, f⟩ := h.enter lo t zero_mem_delta c e
  have p := h.carry lo x ⟨0, zero_mem_delta, c⟩
  exact ⟨_, ⟨p.all m, (p.inked m).mpr n⟩, (f m).symm⟩

theorem long : w.RailsLong where
  place := h.place lo
  steady := h.steady lo
  center := h.center lo
  slip := h.slip lo
  admit := h.adhere
  fade := h.shelter_fade
  carry := h.carry lo
  enter s _ m _ p := h.enter lo s m p
  diameter := h.diameter
  edge := h.edge
  thresholds := h.thresholds
  clopen := h.clopen lo

end Pack

omit [Zoom] in
public theorem sill [Pen.Press] [VisorTheory] [Fares] [Travel] [Calendar] [Shell] [Heads]
    [Geo.Return] : Sill where
  survey v g := ⟨(pack v g).rails, (pack v g).long⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Keyway.Wallet.sill

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet
