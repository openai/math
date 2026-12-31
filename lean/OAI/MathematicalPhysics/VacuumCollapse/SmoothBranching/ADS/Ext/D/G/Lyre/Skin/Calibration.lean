module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Wing.Legal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Parade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Skin.Pitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Stack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Read
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Album
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsJump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.StubsReturn

/-!
# Calibration by chords of the annulus

* Extracting the geometry from coils.
* Extra-clock calibration: torque from meridian yaw.
* Symbol parity; hinge continuation and rolling a ruling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Skin

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
## Coil: extracting the calibration geometry from chord estimates
-/

section
namespace Cast

open Head Geo DSL ZoomCalc Axis
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

variable [Pen.Press] [Camera] [CameraLaw]
variable {p : Concert m} {s : Skin m}

variable (g : s.Cast p) (h : Hue m)
include g

/-- An album for each hue. -/
def album := Classical.choose (CameraLaw.album (p.picture h.band) (g.ready.picture _))

theorem photo : (g.album h).Valid :=
  Classical.choose_spec (CameraLaw.album (p.picture h.band) (g.ready.picture _))

/-- The coil underlying this hue. -/
def coil : Coil := { (g.album h).coil h.seat with spindle := s.b.spindle h }

theorem camera : g.coil h = (g.album h).coil h.seat := by
  unfold coil
  rw [g.spindle]
  rfl

local notation "c" => g.coil h
local notation "r" => Picture.gear (p.picture h.band)

theorem tuned : (c).Tuned := by rw [g.camera]; exact (g.photo h).tuned _

theorem fits : (c).Fits r := by rw [g.camera]; exact (g.photo h).fits _

theorem rising [Jump] : (c).Rising := Jump.coil (g.tuned h)

theorem duration : s.b.dur h = (c).ℓ := by
  rw [g.well.register.dur, g.f]
  rfl

theorem half : (s.perch h).edge = Signals.half (c).toPattern := by
  rw [show (s.perch h).edge = s.edge h from rfl, g.edge, g.duration]
  rfl

section
omit [CameraLaw]

theorem gear : s.podium h = (r).b := by
  rw [podium, g.f, mul_left_comm]
  rfl

theorem cost_fine : 1000 * p.cost ≤ s.fineFee := by
  apply le_trans (le_trans (by linarith only [g.ready.cost]) g.ready.buffer)
  rw [← g.f]
  eprice [g.pos]

theorem width : 2 * s.fineFee ≤ (r).b := by
  rw [← g.gear]
  linarith only [(g.podium_range h).1, g.fine_pos]

end

theorem rich [ChartTheory] : (c).wing.chart.Rich (r).b s.fineFee :=
  let d := (g.tuned h).chart (g.fits h).fee Unit
  let t := ChartTheory.chartVision d
    (by linarith only [g.width h, g.fine_pos])
    (by linarith only [(g.tuned h).pattern.cost_pos])
  { t.rich 0 with
    dif_pos := fun v _ u => ((t.rich 0).dif_pos v u).mono (neg_le_neg g.cost_fine)
    dif_back := fun v w _ u => ((t.rich 0).dif_back v w u).mono (neg_le_neg g.cost_fine) }

section
omit [CameraLaw]

theorem unit_price : Price (-s.fineFee) s.kit.unit := by
  rw [g.unit]
  exact (Spring.unit g.ready.regular).val.mono (by linarith only [g.cost_fine, g.ready.cost])

theorem unit_low : Low s.fineFee s.kit.unit := by
  rw [g.unit]
  exact (Spring.low_unit g.ready.regular).mono (by linarith only [g.cost_fine, g.ready.cost])

end

local notation "d" => s.perch h

theorem raw [ChartTheory] : (d).Raw p.A.gCart r s.fineFee where
  fee := g.fine_pos
  width := g.width h
  single := (g.fits h).tiled
  unit := g.unit_price
  unit_low := g.unit_low
  chart := g.rich h
  legal := (g.tuned h).legal (g.fits h) fun x _ => by
    change s.kit.unit⁻¹ ^ 2 • p.A.gCart x = (1 / p.A.pocketUnit) ^ 2 • p.A.gCart x
    rw [g.unit, one_div]
  quality := (g.tuned h).quality (g.fits h) _
  derivative _ _ _ := rfl
  optical z l := ((g.tuned h).u z l).trans (show 1 ^ 2 * _ = _ from by rw [one_pow, one_mul])

theorem scroll [ChartTheory] : (d).Scroll (s.podium h) s.fineFee := by
  rw [g.gear]
  exact (g.raw h).scroll

variable [Jump]

theorem glint {a} (ha : s.b.Lit h a) : (c).Glint a :=
  (g.rising h).glint (Stave.Bright.pos ha)

theorem place {a} (ha : s.b.Lit h a) : (d).pos a = p.A.pocketChart ((c).pocket a) :=
  ((g.tuned h).place (g.glint h ha).center (g.glint h ha).wavy).pos

theorem tube {a} (ha : s.b.Lit h a) : (d).pos a ∈ p.A.tube := by
  have band := (g.glint h ha).band
  rw [g.place h ha]
  change p.A.Wide (p.A.pitch (p.A.chart (p.A.pocket _)))
  rw [g.ready.regular.pitch_chart band]
  exact band

theorem surface [ArcTheory] : (d).Local p.A.gCart s.fineFee := by
  have t := g.ready.regular.cart_reg
  have w : p.cost ≤ s.fineFee := by linarith only [g.ready.cost, g.cost_fine]
  exact
    { lifts := t.lifts.mono (Set.image_subset_iff.mpr fun _ => g.tube h)
      hol := fun _ ha => (t.hol _ (g.tube h ha)).mono fun _ x => High.mono x w
      symm := fun _ ha => g.ready.regular.cart_symm (g.tube h ha)
      negative := fun _ ha => g.ready.regular.cart_det (g.tube h ha)
      price := fun _ ha => (t.val _ (g.tube h ha) _ (mem_disc_self ..)).mono (neg_le_neg w)
      screen := fun _ => g.screen }

theorem rack [ArcTheory] [ChartTheory] : (d).Rack p.A.gCart (s.podium h) s.fineFee := by
  rw [g.gear]
  exact (g.raw h).rack (g.surface h)

theorem time {a} (ha : s.b.Lit h a) : Price 0 a.2 :=
  have v := (g.tuned h).pattern
  (((Price.ofNat 3).mul v.length.price).mono (by simpa using v.fee_pos.le)).of_abs_le
    ((g.glint h ha).size.trans (le_abs_self _))

omit [Jump] in
theorem edge_price : Price 0 (s.edge h) := by
  have v := (g.tuned h).pattern
  change Price 0 (d).edge
  rw [g.half]
  exact (v.χ.price.mul v.length.price).mono (add_nonneg v.buffer_pos.le v.fee_pos.le)

/-! ## Depth unit at bottom -/

section
omit [CameraLaw] [Jump]

abbrev depthCost (s : Skin m) := s.f * (2 * db m)

omit g [Pen.Press] [Camera] [Zoom] in
private theorem scale0 : (0 : Band m).scale = Spice.start m := by
  simp [Band.scale, Band.scope, Band.gap, Spice.first]

theorem W_eq : p.d.W = mon (2 * (s.f * Spice.start m)) := by
  rw [g.f]
  change mon (Depth.W p.x) = _
  congr 1
  have nz : (m.ratio : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (one_pos.trans m.one_lt_ratio)).ne'
  unfold Depth.W Depth.D0 Depth.U Concert.f Spice.start Spice.sig
  field_simp

theorem δ_sq : p.d.δ ^ 2 = mon (depthCost s) := by
  rw [depthCost, g.f, mul_left_comm, two_mul, mon_add]
  exact sq _

theorem bottom_low : Low (depthCost s) (s.bottom p.d) := by
  rw [bottom, g.δ_sq, g.W_eq]
  split
  · exact (ExactPrice.mon _).low
  · apply (ExactPrice.mon _).low.mono
    rw [depthCost, mul_left_comm 2, ← scale0]
    gcongr
    · exact g.pos.le
    · exact (G.Band.scale_bounds _).2.le

end

omit [Jump] in
theorem bottom_le (e : s.enjoys h) : s.bottom p.d ≤ (c).diam := by
  change _ ≤ (mon (p.f * h.band.scale)) ^ 2
  rw [bottom, g.δ_sq, g.W_eq, sq, ← mon_add, ← two_mul, ← g.f]
  split
  · apply mon_strictAnti.antitone
    rw [depthCost, mul_left_comm 2]
    gcongr
    · exact g.pos.le
    · exact h.band.scale_bounds.2.le
  · rename_i k
    rw [e.resolve_left k, scale0]

omit [CameraLaw] [Jump] in
theorem bottom_pos : 0 < s.bottom p.d := by
  rw [bottom, g.δ_sq, g.W_eq]
  split <;> exact mon_pos _

/-! ## Propagation: widths -/

section
omit [CameraLaw] [Jump]

theorem depth_gap : s.fineFee + (depthCost s + p.cost) ≤ s.rangeWidth := by
  have : depthCost s + 2 * s.fineFee ≤ s.rangeWidth := by
    have : 100 * s.fineFee ≤ s.f * db m := by eprice [g.pos]
    unfold depthCost rangeWidth
    linarith only [this, g.fine_pos]
  linarith only [this, g.cost_fine, g.ready.cost]

theorem shadow {x y} (tx : s.Stage x) (ty : s.Stage y) (a : x ∈ s.shutter)
    (hy : y ∈ disc (depthCost s + p.cost) x) : y ∈ s.shutter := by
  obtain ⟨b, _, test⟩ := g.shutter
  have bound := Spring.level_high g.ready.regular hy
  rw [add_sub_cancel_right] at bound
  apply (test y ty).mpr
  intro ε pos
  have h := half_pos pos
  have lo := (ExactPrice.real h.ne').low.mul g.bottom_low
  rw [zero_add] at lo
  have hp : 0 < K.real (ε/2) := (map_zero _).symm.trans_lt (K.real_strictMono h)
  have gap := bound.abs_lt lo
  rw [abs_of_pos (mul_pos hp g.bottom_pos)] at gap
  rw [← add_halves ε, map_add]
  linarith only [(abs_lt.mp gap).1, (test x tx).mp a _ h]
end

variable [ChartTheory]

omit [Jump] in
theorem stage (e : s.enjoys h) {a} (ha : a ∈ (d).lit) : s.Stage ((d).pos a) :=
  ⟨h, e, (g.scroll h).root ha⟩

section
omit [Jump]
variable [ArcTheory]

theorem sill (e : s.enjoys h) {a} (ha : a ∈ (d).sill) : disc s.rangeWidth a ⊆ (d).sill :=
  fun _ b =>
    let i := (g.scroll h).wide ha.1 (High.mono b (g.podium_le h))
    ⟨i, g.shadow (g.stage h e ha.1) (g.stage h e i) ha.2
      ((g.scroll h).maps ha.1 (g.podium_le h) g.depth_gap b)⟩

theorem tent (e : s.enjoys h) {a} (ha : a ∈ (d).tent) : disc s.rangeWidth a ⊆ (d).tent :=
  fun _ b => ⟨(g.scroll h).stable ha.1 (High.mono b (g.podium_le h)),
    (g.sill h e ⟨(g.scroll h).attaches ha.1, ha.2⟩ b).2⟩

theorem cart (e : s.enjoys h) {x} (hx : x ∈ s.shutter ∩ s.footprint h) :
    disc s.rangeWidth x ⊆ s.shutter ∩ s.footprint h := by
  obtain ⟨hx, a, ha, rfl⟩ := hx
  intro y hy
  obtain ⟨b, hb, rfl⟩ := (g.scroll h).near ha hy (g.podium_le h)
    (by linarith only [g.podium_range h, g.fine_pos])
  refine ⟨g.shadow (g.stage h e ((g.scroll h).attaches ha))
    (g.stage h e ((g.scroll h).attaches hb)) hx (High.mono hy ?_), b, hb, rfl⟩
  linarith only [g.depth_gap, g.fine_pos]

end

/-! ## Propagation: bridge intervals -/

omit [ChartTheory] [Jump] in
theorem switch (l) : (c).switch l = 0 := by
  have w : (c).ribbon.west = false := (g.photo h).west _
  have e : (c).ribbon.east = false := (g.photo h).east _
  simp only [Coil.switch, Signals.switch, Geo.Ribbon.side, w, e, Bool.false_eq_true,
    false_and, ↓reduceIte, zero_mul, zero_div]

section
omit [ChartTheory]
variable {l : Launch K} (sh : 0 < (g.coil h).wing.shine l)
include sh

theorem left {t} (ht : t ≤ -(d).edge) : (d).wing.latch l t = 0 :=
  (g.rising h).hinge_left (a := (l, t)) ((g.tuned h).lit.pure sh)
    (by rwa [g.switch, zero_sub, ← g.half])

theorem right {t} (ht : (d).edge ≤ t) : (d).wing.latch l t = 1 :=
  (g.rising h).hinge_right (a := (l, t)) ((g.tuned h).lit.pure sh)
    (by rwa [g.switch, zero_add, ← g.half])

theorem pass {u t} (k : (d).wing.Pass l u t) : t ∈ (d).bridge u := by
  rcases k with rfl | ⟨p, n⟩ | ⟨p, n⟩
  · exact .inl Set.right_mem_uIcc
  · have b : -(d).edge < t := lt_of_not_ge fun e => n (g.left h sh e)
    exact .inl (Set.mem_uIcc_of_le b.le p.le)
  · have b : t < (d).edge := lt_of_not_ge fun e => n (g.right h sh e)
    exact .inr (Set.uIcc_comm u (d).edge ▸ Set.mem_uIcc_of_le p.le b.le)

end

variable (e : s.enjoys h)

include e in
omit [Jump] in
theorem canvas {a} (sh : 0 < (c).wing.shine a.1) (ha : a ∈ (d).sill) :
    (c).wing.canvas a = 1 := by
  obtain ⟨b, hb, eq⟩ := g.shutter
  have w := (eq _ (g.stage h e ha.1)).mp ha.2 (1/100) (by norm_num)
  rw [map_div₀, map_one, map_ofNat] at w
  have bound : -0.1 * (c).diam ≤ (c).b.level ((c).wing.chart.pos a) := by
    change _ ≤ p.A.level ((d).pos a)
    linarith only [w, hb.1, g.bottom_le h e, g.bottom_pos]
  have l : 0 < (c).wing.chart.light a := ha.1.pos
  rw [g.camera] at *
  exact ((g.photo h).look _).canvas sh l bound

include e in
omit [ChartTheory] [Jump] in
theorem floor : 0.00001 * s.bottom p.d ≤ (c).floor := by
  change _ ≤ 0.2 * 1e-4 * (c).diam
  linarith only [g.bottom_le h e, g.bottom_pos]

omit [ChartTheory] in
theorem behind (l) {u t} (k : t ∈ (d).bridge u) :
    t ∈ Signals.behind (c).toPattern ((c).switch l) u := by
  rw [g.switch]
  unfold Perch.bridge at k
  rw [g.half] at k
  have m := (g.rising h).half_pos
  rcases k with k | k <;> rcases Set.mem_uIcc.mp k with k | k
  all_goals
    constructor
    · rw [min_le_iff]; first | exact Or.inl k.1 | right; linarith only [m, k.1]
    · rw [le_max_iff]; first | exact Or.inl k.2 | right; linarith only [m, k.2]

include e in
theorem spans {l} (sh : 0 < (c).wing.shine l)
    {t u} (ha : (l, u) ∈ (d).sill) (k : t ∈ (d).bridge u) : (l, t) ∈ (d).sill := by
  have pos : 0 < (c).wing.canvas (l, u) := (g.canvas h e sh ha).symm ▸ one_pos
  have ⟨p0, p1⟩ := (g.rising h).behind pos (g.behind h l k)
  have lit : (l, t) ∈ (d).lit := by
    change Stave.Bright ((d).wing.chart.light _)
    rw [(g.scroll h).light (pos.trans_le p0)]
    exact ⟨1, one_pos, (map_one _).le⟩
  have level {a} (l : a ∈ (d).lit) : p.A.level ((d).pos a) = (c).depth a :=
    (g.glint h l).level
  obtain ⟨b, hb, eq⟩ := g.shutter
  refine ⟨lit, (eq _ (g.stage h e lit)).mpr ?_⟩
  intro ε hε
  rw [level lit]
  apply le_trans (le_min ?_ ?_) p1
  · exact (sub_le_self _ (mul_nonneg
      ((map_zero _).symm.trans_le (K.real_strictMono hε).le) g.bottom_pos.le)).trans
      (hb.2.trans (g.floor h e))
  · rw [← level ha.1]
    exact (eq _ (g.stage h e ha.1)).mp ha.2 ε hε

variable [ArcTheory] [TransferTheory] [FilterTheory]

include e in
theorem propels : s.Propels h s.rangeWidth where
  lit := (g.scroll h).attaches
  beam sh :=
    { channel := (g.raw h).legal.channel (g.rack h).hinge sh
      left := g.left h sh le_rfl
      right := g.right h sh le_rfl
      pass := g.pass h sh
      canvas := g.canvas h e sh
      spans := g.spans h e sh }
  sill := g.sill h e
  tent := g.tent h e
  cart := g.cart h e

/-- Geometry for calibration. -/
theorem act : s.Act p where
  toCast := g
  rack h := g.rack h
  scroll h := g.scroll h
  propels h e := g.propels h e
  time h _ := g.time h
  edge_price := g.edge_price
  unit_price := g.unit_price
  unit_low := g.unit_low

end Cast
end

/-!
## Pitch of the extra clock

Verification of the torque condition driving the extra-clock socket.
We use calibration of slope relative to the spindle at a bright chart
point and the incoming meridian frame there.
-/

section
namespace Cast

open Head Geo DSL ZoomCalc Axis
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

variable [Pen.Press] [Camera] [CameraLaw] [Jump]
variable {p : Concert m} {s : Skin m} (g : s.Cast p) (h : Hue m)
include g

local notation "c" => g.coil h

/-- Center of one placement. -/
abbrev center (a : Coord K) := (c).spindle.center a.1

abbrev thread (a : Coord K) := (c).chord (g.center h a)

variable {a : Coord K} (ha : s.b.Lit h a)
include ha

local notation "q" => g.thread h a
local notation "y" => g.center h a

theorem safe : (q).Safe (c).toPattern y (c).k :=
  (g.tuned h).safe (g.glint h ha).center

theorem wavy : (c).wavy y a := (g.glint h ha).wavy

theorem pocket_of {v} (k : (c).wavy y v) : (c).pocket v = (q).pos v :=
  ((g.tuned h).place (g.glint h ha).center k).play

theorem pocket : (c).pocket a = (q).pos a :=
  g.pocket_of h ha (g.wavy h ha)

theorem pocket_depth : Price (2 * (c).fee) ((c).pocket a 2) := by
  rw [g.pocket h ha]
  exact ((g.safe h ha).short (g.wavy h ha)).1

theorem velocity [ArcTheory] (v) :
    HasDifZ (c).pocket a v (difZ (q).pos a v) := by
  have t := g.tuned h
  have h0 := g.wavy h ha
  have reg : HolAt (q).pos a := ⟨_, (g.safe h ha).pos_rate.hol _ (t.pattern.window h0)⟩
  refine (reg.hasDifZ v).congr ⟨2 * (c).fee, ?_⟩
  intro b hb
  have w : (c).wavy y b := by
    have x : High (2 * (c).fee) (b.1 2 - a.1 2) := (High.fst hb).apply 2
    have z : High (c).fee (b.2 - a.2) :=
      (High.snd hb).mono (by linarith only [t.pattern.fee_pos])
    exact ⟨by simpa [Pattern.pure] using x.price.add h0.1,
      by simpa using z.price.add h0.2⟩
  exact (g.pocket_of h ha w).symm

omit ha
section
omit [Jump]

theorem pitch_eq : s.pitch = (c).pitch := by rw [Skin.pitch, g.f]; rfl

theorem pitch_knob : s.b.pitch = (c).d.pi := by
  rw [g.well.register.pitch, g.f]
  exact p.pitchFee_eq.symm

theorem angle_eq : s.b.angle h = (c).k := by rw [g.well.register.angle]; rfl

end

local notation "B" => s.f * db m

/-- Desired leading pitch defect. -/
def spur (s : Skin m) (h : Hue m) : K :=
  (s.b.angle h * s.b.pitch) ^ 2 / 2

omit g [Request] [Design] [Forecast] [Pen.Press] [Camera] [CameraLaw] [Jump] in
private theorem half_den : ExactPrice 0 (2 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (by norm_num : (2 : ℝ) ≠ 0)

section
omit [CameraLaw] [Jump]

theorem spur_exact : ExactPrice (2 * s.pitch) (spur s h) := by
  rw [spur, g.well.register.angle, g.well.register.pitch]
  have n : tune h ≠ 0 := by linarith only [(tune_bounds h).1]
  simpa [Skin.pitch] using ((ExactPrice.real n).mul (ExactPrice.mon s.pitch)).pow 2
    |>.div half_den

theorem turn_exact : ExactPrice 0 s.b.turn := by
  rw [g.well.register.turn]; simpa using half_den.mul ExactPrice.pi_const

end

omit [CameraLaw] [Jump] in
theorem pitch_gap : 10 * s.pitch ≤ B := by eprice [g.pos]

variable {l : E.Place.Lamp} (k : s.Uses p.A l)
include k

omit g [Pen.Press] [Camera] [CameraLaw] [Jump] in
theorem torque_eq (a) : s.kit.torque h a = s.b.turn * l.M * spur s h := by
  rw [k.torque, spur, ← mul_div_assoc]

omit [CameraLaw] [Jump] in
theorem low (a) {η : K} (hη : IntK η) (hne : η ≠ 0) :
    Low (-(s.f * (db m * 2.2))) (η * s.kit.torque h a) := by
  obtain ⟨w, _, hl⟩ := k.clear
  rw [torque_eq h k]
  apply ((Roll.low_int hη hne).mul
    ((g.turn_exact.low.mul (Read.freq_low hl)).mul (g.spur_exact h).low)).mono
  linarith only [g.pitch_gap]

include ha in
/-- Defect from meridian tangency. -/
theorem slope [OrthoTheory] :
    Price (2.5 * s.pitch) (difZ l.C ((c).pocket a) (difZ (q).pos a (Wing.unit 3)) - spur s h) := by
  obtain ⟨w, hw, hl⟩ := k.clear
  rw [spur, g.angle_eq h, g.pitch_knob h, g.pitch_eq h, g.pocket h ha]
  apply Read.clock_yaw (g.tuned h).pattern (g.safe h ha) hl _ _ (Read.inv_k_price hl)
    (g.wavy h ha)
  · rw [← g.pitch_eq h]; exact (mul_le_mul_of_nonneg_left hw (by norm_num)).trans
      (by eprice [g.pos])
  · rw [← g.pitch_eq h]; exact g.pitch_gap

/-! ## Active use of the extra clock -/

variable [ArcTheory] [ChartTheory]
variable {η : K} (hh : IntK η) (b : s.band η) (e : s.enjoys h)
include hh b e

local notation "d" => s.perch h

omit [Jump] in
/-- Through an aperture point (very slightly stronger for the hol proof). -/
theorem agrees (t : a ∈ (d).tent) (ap : (d).pos a ∈ s.apron)
    {v : KV 4} (hv : v ∈ p.A.pocketBand)
    (near : p.A.pocketChart v ∈ disc s.shortWidth ((d).pos a)) :
    s.xi η (p.A.pocketChart v) = KC.wave (η * l.χ v) := by
  have f : (d).pos a ∈ s.shutter ∩ s.footprint h := ⟨t.2, _, t.1, rfl⟩
  have site {x} (j : x ∈ s.shutter ∩ s.footprint h) : x ∈ s.site := ⟨j.1, h, e, j.2⟩
  exact k.xi hv
    (site (g.cart h e f (High.mono near (by
      have : 0 < B := by eprice [g.pos]
      unfold rangeWidth shortWidth; linarith only [this]))))
    (k.apron (site f) ap near) hh b

variable (t : a ∈ (s.perch h).tent) (ap : (s.perch h).pos a ∈ s.apron)
include t ap

theorem play {a'} (v : s.b.Lit h a')
    (near : (d).pos a' ∈ disc s.shortWidth ((d).pos a)) :
    s.xi η ((d).pos a') = KC.wave (η * (l.M * l.C ((c).pocket a'))) := by
  rw [g.place h v] at *
  exact g.agrees h k hh b e t ap (g.glint h v).band near

theorem hol [ElemTheory] : Hol (s.xi η) (disc s.baseWidth ((d).pos a)) := by
  have lit := (g.scroll h).attaches t.1
  obtain ⟨w, hw, hl⟩ := k.clear
  have pos : 0 < B := by eprice [g.pos]
  have depth : High s.pitch ((c).pocket a 2) := (g.pocket_depth h lit).high (by
    rw [g.pitch_eq h]
    have i := (g.tuned h).pattern
    linarith only [i.fee_ge, i.pitch_pos])
  have wf : 100 * s.fee ≤ s.pitch := by eprice [g.pos]
  have cf : 100 * p.cost ≤ s.pitch := by
    have x := g.cost_fine
    unfold fineFee at x
    linarith only [x, wf, g.ready.cost]
  rw [g.place h lit]
  apply Hol.mono (Read.hol_cart_wave hl (b.1.mono (by linarith only [pos])) g.ready.regular
    (by linarith only [cf, g.pitch_gap, pos])
    (depth.mono (by linarith only [hw, wf]))
    (depth.mono (by linarith only [cf, g.ready.cost])) ?_)
  · intro _ hy
    apply High.mono hy
    unfold baseWidth
    linarith only [pos]
  · intro _ hu hv
    apply g.agrees h k hh b e t ap hu
    rw [g.place h lit]
    exact High.mono hv (by unfold shortWidth; linarith only [pos])

theorem plays :
    s.xi η ((d).pos a) = KC.wave (η * (l.M * l.C ((c).pocket a))) :=
  g.play h k hh b e t ap ((g.scroll h).attaches t.1) (mem_disc_self ..)

local notation "X" => s.xi η (Perch.pos d a)
local notation "δ" => difZ l.C (Coil.pocket c a) (difZ (Chord.pos q) a (Wing.unit 3))

variable [ElemTheory]

theorem hits :
    difZ (s.xi η) ((d).pos a) (((d).J a).col 3) =
      X * KC.I * (algebraMap K KC (s.b.turn * (η * (l.M * δ)))) := by
  have p0 := g.scroll h
  have lit := p0.attaches t.1
  have dpos := (p0.chart.pos.holAt a).hasDifZ (Wing.unit 3)
  have hx : HolAt (s.xi η) ((d).pos a) := ⟨_, g.hol h k hh b e t ap⟩
  obtain ⟨w, _, hl⟩ := k.clear
  have reg (v) : HolAt l.C v := ⟨_, hl.hol v⟩
  have dl := (g.velocity h lit (Wing.unit 3)).comp (reg _)
  rw [g.plays h k hh b e t ap, g.well.register.turn, map_mul, map_mul _ 2, map_ofNat,
      ← mul_assoc _ (2 * (algebraMap K KC K.pi))]
  apply (dpos.comp hx).uniq
  refine (((dl.const_smul l.M).const_smul η).wave).congr ?_
  let width := max (s.podium h) (s.fineFee + s.shortWidth)
  refine ⟨width, fun _ hy => ?_⟩
  exact (g.play h k hh b e t ap
    (p0.wide lit (High.mono hy (le_max_left ..)))
    (p0.maps lit (le_max_left ..) (le_max_right ..) hy)).symm

variable [OrthoTheory]

theorem whistles : s.Whistles η h a where
  unit := by
    change X * star X = 1
    rw [g.plays h k hh b e t ap]
    rw [← starRingEnd_apply, KC.conj_wave, ← KC.wave_add, add_neg_cancel,
      KC.wave_zero]
  hol := g.hol h k hh b e t ap
  low := g.low h k a hh
  along ne := by
    let r := δ / spur s h
    let ω := η * s.kit.torque h a
    change Price _ (mute ω * difZ (s.xi η) ((d).pos a) (((d).J a).col 3) - X)
    have w : algebraMap K KC ω ≠ 0 := (g.low h k a hh ne).ofK.ne_zero
    have n := (g.spur_exact h).low.ne_zero
    rw [g.hits h k hh b e t ap, show s.b.turn * (η * (l.M * δ)) = ω * r by
          unfold ω r; rw [torque_eq h k]; field_simp,
        map_mul,
        ← mul_assoc (mute ω), mul_left_comm _ X, mute_I]
    have ry : Price (2.5 * s.pitch - 2 * s.pitch) (r - 1) := by
      rw [show r - 1 = (δ - spur s h) / spur s h by unfold r; rw [sub_div, div_self n]]
      exact (g.slope h ((g.scroll h).attaches t.1) k).div (g.spur_exact h).low
    have x : Price 0 X := by rw [g.plays h k hh b e t ap]; exact .wave _
    change Price _ (X * (algebraMap K KC ω)⁻¹ * _ - X)
    rw [mul_assoc X, inv_mul_cancel_left₀ w,
      ← mul_sub_one, ← map_one (algebraMap K KC), ← map_sub]
    exact (x.mul ry.ofK).mono (by eprice [g.pos])

omit k hh b e t ap

theorem whistleOK : s.WhistleOK := by
  intro ν hn bn i ei z tz pn
  by_cases n : ν = 0
  · subst ν
    exact
      { unit := by simp [g.zero]
        hol := by rw [show s.xi 0 = fun _ => 1 from funext g.zero]; exact .const _
        low := fun h => (h rfl).elim
        along := fun h => (h rfl).elim }
  obtain ⟨_, use⟩ := g.wide (bn.2 n)
  exact g.whistles i use hn bn ei tz (pn n)

end Cast
end

/-!
## Rolling a ruling

Every axial motion takes a ruling through a lit point to another
one, with matching wings and algebraic data. This includes returns
of a content-independent nature: duplicate coordinates.
-/

open Head Geo DSL ZoomCalc Axis
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

open Rotate

/-- Along corresponding launches. -/
structure Round (s : Skin m) (φ : Map) (h : Hue m) (l l' : Launch K) : Prop where
  shine : (s.b.wing h).shine l' = (s.b.wing h).shine l
  canvas (t) : (s.b.wing h).canvas (l', t) = (s.b.wing h).canvas (l, t)
  latch : (s.b.wing h).latch l' = (s.b.wing h).latch l
  light (t) : (s.b.chart h).light (l', t) = (s.b.chart h).light (l, t)
  pos {t} : s.b.Lit h (l, t) →
    (s.b.chart h).pos (l', t) = φ.iso.pos ((s.b.chart h).pos (l, t))
  echo {t} : s.b.Lit h (l, t) → s.kit.Echo φ h (l, t) (l', t)

variable {s : Skin m} {φ : Map} {h : Hue m} {l l' : Launch K}

namespace Round

variable (r : s.Round φ h l l')
include r

theorem pass {a b} :
    (s.b.wing h).Pass l' a b ↔ (s.b.wing h).Pass l a b := by
  rw [Wing.Pass, Wing.Pass, r.latch]

theorem tick (t) : (s.b.wing h).tick l' t = (s.b.wing h).tick l t := by
  rw [Wing.tick, Wing.tick, r.latch]

theorem lit {t} (ht : s.b.Lit h (l, t)) : s.b.Lit h (l', t) := by
  rw [Roll.Lit, r.light]
  exact ht

theorem attach {t} (ht : Attached (s.b.wing h) (l, t)) : Attached (s.b.wing h) (l', t) := by
  unfold Attached
  dsimp only
  rw [r.shine, r.canvas]
  exact ht

end Round

namespace Cast

variable [Pen.Press] [Camera] [CameraLaw] [Jump]
variable {p : Concert m} (g : s.Cast p)
include g

local notation "c" => g.coil h

private theorem isWavy {a} (ha : s.b.Lit h a) : (c).Wavy a :=
  ⟨_, (g.glint h ha).center, (g.glint h ha).wavy⟩

variable [Return]

private theorem round_of {a} (ha : s.b.Lit h a) {u v} (e : (c).az u v = φ.iso) :
    s.Round φ h a.1 ((c).moveLabel a.1 u v) := by
  have p : (c).Pure a.1 := ⟨_, (g.glint h ha).center, (g.glint h ha).wavy.1⟩
  have q (t) := (g.tuned h).roll_long (a := (a.1, t)) p u v
  have r {t} (ht : s.b.Lit h (a.1, t)) := (g.tuned h).roll (g.isWavy ht) u v
  exact
    { shine := (q 0).shine
      canvas := fun t => (q t).canvas
      latch := funext fun t => (q t).hinge
      light := fun t => (q t).light
      pos := fun ht => by rw [← e]; exact (r ht).pos
      echo := fun {t} ht =>
        { axial := ⟨_, _, e.symm⟩
          pol := (r ht).pol 0
          w := (r ht).w 0
          jac := by
            rw [← e]
            ext i j
            exact congrFun ((r ht).dif_pos (Wing.unit j)) i } }

theorem round (ax : Axial φ) {a} (ha : s.b.Lit h a) : ∃ l', s.Round φ h a.1 l' :=
  let ⟨t, z, e⟩ := ax
  let ⟨_, _, y⟩ := (g.tuned h).exists_az t z
  ⟨_, g.round_of ha (y.trans e.symm)⟩

variable [ChartTheory]

theorem return_pair {a b} (ha : s.b.Lit h a) (e : (s.b.chart h).Same a b) :
    a.2 = b.2 ∧ s.Round .ident h a.1 b.1 := by
  have j : (s.b.chart h).Legal := (g.scroll h).chart.toLegal
  obtain ⟨z, _, k⟩ := (g.tuned h).duplicate e.left e.right e.pos.symm
  let ψ : Map := ⟨(c).az 0 z, false⟩
  have r : s.Round ψ h a.1 b.1 := by
    rw [k]
    exact g.round_of ha rfl
  have same {t} (ht : s.b.Lit h (a.1, t)) : (s.b.chart h).Same (b.1, t) (a.1, t) :=
    let u := Stave.Bright.pos ht
    ⟨Stave.Bright.pos (r.lit ht), u, (j.deck_pos e u).symm⟩
  exact ⟨j.deck_snd e, { r with
    pos := fun ht => by simpa only [Map.iso_ident, Iso.pos_ident] using (same ht).pos
    echo := fun ht => { r.echo ht with
      axial := .ident
      jac := by
        rw [Map.iso_ident, Iso.m_ident, one_mul, Roll.jac, Roll.jac, j.deck_dif (same ht)] } }⟩

theorem echo (ax : Axial φ) {a b} (ha : s.b.Lit h a) (hb : s.b.Lit h b)
    (e : (s.b.chart h).pos b = φ.iso.pos ((s.b.chart h).pos a)) :
    s.kit.Echo φ h a b := by
  obtain ⟨l', r⟩ := g.round ax ha
  have u := r.lit ha
  obtain ⟨t, d⟩ := g.return_pair u
    ⟨Stave.Bright.pos u, Stave.Bright.pos hb, (r.pos ha).trans e.symm⟩
  have eq : b = (b.1, a.2) := Prod.ext rfl t.symm
  rw [eq]
  exact
    { axial := ax
      jac := ((d.echo u).jac.trans (show 1 * _ = _ from one_mul _)).trans (r.echo ha).jac
      pol := (d.echo u).pol.trans (r.echo ha).pol
      w := (d.echo u).w.trans (r.echo ha).w }

private theorem moves (ax : Axial φ) {x} (hx : x ∈ s.footprint h) :
    φ.iso.pos x ∈ s.footprint h := by
  obtain ⟨a, ha, rfl⟩ := hx
  have u := (g.scroll h).attaches ha
  obtain ⟨_, r⟩ := g.round ax u
  exact ⟨_, r.attach ha, r.pos u⟩

theorem footprint (ax : Axial φ) (h x) :
    φ.iso.pos x ∈ s.footprint h ↔ x ∈ s.footprint h :=
  ⟨fun hx => φ.iso.pos_symm_pos x ▸ g.moves ax.symm hx, g.moves ax⟩

omit [Jump] [Return] in
theorem stage_of (e : s.enjoys h) {x} (hx : x ∈ s.footprint h) : s.Stage x := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact g.stage h e ((g.scroll h).attaches ha)

private theorem move_site (ax : Axial φ) {x} (hx : x ∈ s.site) : φ.iso.pos x ∈ s.site := by
  obtain ⟨hx, h, u, w⟩ := hx
  have w' := g.moves ax w
  refine ⟨?_, h, u, w'⟩
  obtain ⟨_, _, test⟩ := g.shutter
  rw [test _ (g.stage_of u w)] at hx
  obtain ⟨t, z, e⟩ := ax
  rw [test _ (g.stage_of u w'), e, Iso.pos_az_eq, Shore, T.Glide.Ann.level,
    g.ready.regular.pitch_time, g.ready.regular.pitch_rot]
  exact hx

theorem site (ax : Axial φ) (x) : φ.iso.pos x ∈ s.site ↔ x ∈ s.site :=
  ⟨fun h => φ.iso.pos_symm_pos x ▸ g.move_site ax.symm h, g.move_site ax⟩

variable [E.Size] {U : Set K4} {i : Mode m K}

variable [ArcTheory] [TransferTheory] [FilterTheory]

omit [Return] in
private theorem here_iff (x i) :
    i ∈ s.plan.here x ↔
      s.plan.Has i ∧ x ∈ s.site ∧
      (whistle i ≠ 0 → x ∈ s.apron) ∧
      ∀ h, (score i h).play → x ∈ s.footprint h :=
  ⟨fun z => ⟨z.1, (g.act.playing z.1).at_site z.2, z.2.2⟩,
   fun z => ⟨z.1, z.2.1.1, z.2.2⟩⟩

theorem here (mov : s.Motion φ U) {x} (hx : x ∈ U) (i) :
    φ.freq false i ∈ s.plan.here (φ.iso.pos x) ↔ i ∈ s.plan.here x := by
  rw [g.here_iff, g.here_iff]
  simp only [has_freq, g.site mov.axial, whistle_freq_ne, hue_freq, g.footprint mov.axial]
  refine and_congr_right fun hi => and_congr_right fun hu => and_congr ?_ Iff.rfl
  exact imp_congr_right fun n => mov.apron hx hu ((g.act.playing hi).band.2 n)

end Cast

/-! ## Round-trip matching of response through an attached root -/

variable [Pen.Press] [Camera] [E.Size]
variable {p : Concert m} {i : Mode m K}

local notation "i'" => φ.freq false i
local notation "r" => score i
local notation "r'" => score (φ.freq false i)
local notation "η" => whistle i
local notation "η'" => whistle (φ.freq false i)
local notation "H" => Score.anchor (score i)

variable [RingTheory] [TransferTheory] [FilterTheory]

theorem Round.eval (d : s.Round φ H l l') (g : s.Playing p i)
    {t} (ht : (l, t) ∈ s.patches r η) {U} (hx : (s.b.chart H).pos (l, t) ∈ U)
    (holds : s.Holds U) {y y'} (fm : FieldMatch φ U y y') (hy : Lifts y) (hy' : Lifts y') (o) :
    (s.kit.segment r' η' l').eval o y' t =
      φ.mat ((s.kit.segment r η l).eval o y t) := by
  have j := g.project.send g.int l o hy
  have j' := g.project.send (φ.cartInt_freq_of false g.int) l' o hy'
  dsimp only [Window.Segment.eval, Kit.segment, Kit.wing] at j j' ⊢
  rw [anchor_freq] at j' ⊢
  have b := g.propels _ g.anchor_e
  have bl := b.beam ht.1.shine_pos
  have bl' := b.beam (d.attach ht.1).shine_pos
  have a := b.lit ht.1
  let c := KC.phase (s.kit.lyric r' η' (l, t) - s.kit.lyric r' η' (l', t))
  have unit : c * star c = 1 := by
    unfold c
    rw [KC.star_def, KC.conj_phase, ← KC.phase_add, add_neg_cancel, KC.phase_zero]
  refine PulsePair.eval_tone bl.channel bl'.channel j j' (s.kit.linear_pulse ..) unit ?_
  intro u hu
  have pass := hu.elim id d.pass.mp
  have lit := (bl.spans ⟨a, ht.2.1⟩ (bl.pass pass)).1
  exact ⟨congrFun d.latch.symm u, (d.tick u).symm,
    (congrArg y' (d.pos lit)).trans (fm (holds _ g.anchor_e _ _ ht.1 ⟨hx, ht.2.1⟩ u pass)),
    (d.echo a).pulse (d.echo lit) ((g.torque ..).trans (g.torque ..).symm)⟩

omit [Pen.Press] [Camera] [RingTheory] [TransferTheory] [FilterTheory] in
theorem Round.cell (d : s.Round φ H l l') {t} (ht : s.b.Lit H (l, t)) (y) :
    let q := s.kit.cell r (l, t)
    let q' := s.kit.cell r' (l', t)
    q'.emit (q'.label (φ.mat y)) = φ.mat (q.emit (q.label y)) := by
  have e := (d.echo ht).pixel
  dsimp only
  rw [e.label, e.emit]

namespace Cast

variable [CameraLaw] [Jump] [Return] [ArcTheory] [ChartTheory]
variable (g : s.Cast p)
include g

theorem accord (hi : s.plan.Has i) : s.Accord i := by
  rintro ⟨l, t⟩ ht ⟨l', t'⟩ e
  have k := g.act.playing hi
  have ha := (g.scroll H).attaches ht.1
  obtain ⟨(eq : t = t'), d⟩ := g.return_pair ha e
  subst t'
  constructor
  · intro y
    have w := d.cell ha y
    dsimp only at w
    rw [Map.mat_ident, Map.mat_ident] at w
    exact w
  · intro y hy o
    have f : FieldMatch Map.ident Set.univ y y := fun x _ => by simp
    have w := d.eval k ht (Set.mem_univ _) (by unfold Holds; intros; trivial) f hy hy o
    rw [Map.mat_ident] at w
    exact w

variable {U} (a : s.Issued) (b : s.Motion φ U)
include a b

private theorem kernel {y y'} (hy : Lifts y) (hy' : Lifts y') (fm : FieldMatch φ U y y')
    {x} (hx : x ∈ U) (hi : i ∈ s.plan.here x ∨ i' ∈ s.plan.here (φ.iso.pos x)) :
    (∀ o, s.kit.op r' η' o y' (φ.iso.pos x) = φ.mat (s.kit.op r η o y x)) ∧
    s.kit.buzz i' y' (φ.iso.pos x) = φ.mat (s.kit.buzz i y x) := by
  have w := g.here b hx i
  have hu := hi.elim id w.mp
  have hu' := w.mpr hu
  have k := g.act.playing hu.1
  obtain ⟨⟨l, t⟩, hl, rfl⟩ := hu.2.2.2 H k.anchor
  have u : (l, t) ∈ s.patches r η := ⟨hl, hu.2⟩
  have ht := (g.scroll H).attaches hl
  obtain ⟨l', d⟩ := g.round b.axial ht
  have eq : (s.b.chart (r').anchor).pos (l', t) =
      φ.iso.pos ((s.b.chart H).pos (l, t)) := by
    rw [anchor_freq]
    exact d.pos ht
  have u' : (l', t) ∈ s.patches r' η' := by
    refine ⟨?_, eq.symm ▸ hu'.2⟩
    rw [Kit.wing_freq]
    exact d.attach hl
  rw [← eq]
  have z := a.responds _ hu.1
  have z' := a.responds _ hu'.1
  constructor
  · intro o
    rw [z.response _ u hy, z'.response _ u' hy', eq, Map.mat_smul, Map.scalar_ofK,
      b.cut hx (k.at_site hu.2), d.eval k u hx b.holds fm hy hy']
  · by_cases q : Kit.pure r η
    · have q' := (pure_freq φ i).trans q
      rw [z.tap q _ u, z'.tap q' _ u', eq, fm hx]
      exact d.cell ht _
    · simp [Kit.buzz, Kernel.localOp, pure_freq, q]

theorem same : s.Same φ U where
  here := g.here b
  C _ _ _ _ f f' h _ v w := (g.kernel a b f.lifts f'.lifts h v w).1 .C
  T _ _ _ _ f f' h _ v w := (g.kernel a b f.lifts f'.lifts h v w).1 .T
  buzz _ _ _ _ f f' h _ v w := (g.kernel a b f.lifts f'.lifts h v w).2

end Cast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Skin
