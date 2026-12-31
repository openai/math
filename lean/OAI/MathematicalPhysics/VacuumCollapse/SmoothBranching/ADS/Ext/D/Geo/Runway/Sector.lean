module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Runway.Chirp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Short-window estimates and the chord-sector theorem

Final part of the short-chord construction for annular packets
(ADS `dann`).

* In a window with depth width of order chord length squared,
  we get the parabolic profile with the bend given by the meridional
  spray, secant bounds, and short-ray warp calibration. Uses analytic
  estimates from the broad chart.
* Assemble the optical chart data with all bounds and rendering,
  to give `D.Geo.Ray`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Runway

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

section
open scoped KArith
open Ultra ZoomCalc T.Glide Set
open scoped Matrix

open DSL

attribute [local instance] Loom.toArcTheory Loom.toElemTheory Loom.toGenericTheory
  Loom.toTransferTheory Loom.toFilterTheory Loom.toSolveTheory Loom.toMeridianTheory
  Loom.toPocketTheory Loom.toLocate

namespace Setup
open scoped Shore ZoomCalc.FPrice ZoomCalc.KRing
variable [Zoom] [Loom] (s : Setup) {a b : Coord K}

/-! ## Anisotropic first-order approximation -/

/-- Slightly relax the time width, so as to take secants later. -/
def Loose (a : Coord K) : Prop :=
  s.p.pure s.y a.1 ∧ Price (s.p.fee - s.p.buffer) a.2

def pin (a : Coord K) := s.r.star (s.peg a.1)

theorem loose (ha : s.p.wavy s.y a) : s.Loose a :=
  ⟨ha.1, ha.2.mono (by karith [s.room])⟩

theorem pin_horizontal (ha : s.Loose a) :
    Price (2 * s.p.fee) (a.1 - (s.pin a).1) :=
  s.peg_price ha.1

theorem pin_near (ha : s.Loose a) :
    Price (s.p.fee - s.p.buffer) (a - s.pin a) := by
  have t : a.2 - (s.pin a).2 = a.2 := sub_zero _
  exact Price.pair ((s.pin_horizontal ha).mono (by karith [s.room])) (by rw [t]; exact ha.2)

theorem pin_disc (ha : s.Loose a) : a ∈ disc s.p.broad (s.pin a) :=
  (s.pin_near ha).high (by karith [s.room])

theorem first_order (ha : s.Loose a) {F : Coord K → K}
    (h : Hol F (disc s.p.broad (s.pin a)))
    (p : ∀ u ∈ disc s.p.broad (s.pin a), Price 0 (F u)) :
    Price (s.p.fee + s.p.buffer)
      (F a - F (s.pin a) - difZ F (s.pin a) (0, 1) * a.2) := by
  rw [← sub_add_sub_cancel _ (difZ F (s.pin a) (a - s.pin a))]
  refine ((h.price_sub_difZ_disc p (s.pin_disc ha) (s.pin_near ha)).mono (by karith [s.room])).add ?_
  have g := h.at_disc mem_disc_self
  have e : a - s.pin a = (a.1 - (s.pin a).1, 0) + a.2 • ((0, 1) : Coord K) := by
    apply Prod.ext <;> simp [pin, Kit.star]
  rw [e, g.difZ_dir_add, g.difZ_dir_smul, smul_eq_mul, mul_comm a.2, add_sub_cancel_right]
  exact (h.price_difZ_disc p mem_disc_self (Price.pair (s.pin_horizontal ha) .zero)).mono
    (by karith [s.room])

theorem proxy_short (ha : s.p.wavy s.y a) :
    Price (s.p.fee + s.p.buffer) (s.proxy a - s.slope (s.r.star (0, 0)) * a.2) := by
  have t := s.first_order (s.loose ha)
    ((s.hol_proxy (s.star (s.peg a.1))).mono (disc_anti (by karith [s.room])))
    (fun _ h => s.proxy_price (s.patch (s.aisle h)))
  rwa [pin, s.proxy_star, sub_zero, ← slope, s.slope_star] at t

theorem vel_loose (ha : s.Loose a) :
    Price s.p.buffer (s.r.vel a - s.r.v) := by
  rw [← s.vel_star (s.peg a.1)]
  exact ((s.hol_vel _).price_sub_disc (fun _ h => s.price_vel (s.aisle h))
    ((s.pin_near ha).high (by karith [s.room])) mem_disc_self (s.pin_near ha)).mono
      (by karith [s.room])

/-! ## Depth acceleration -/

def B := bend s.p.b s.y

theorem bend_price : Price 0 s.B := by
  have h : s.B ∈ Icc 0.499 0.501 := (Locate.bend_ok s.h.regular).range s.pocket
  exact bounded6 (by kshore [h])

theorem bend_eq (z) :
    connection s.r.g (s.r.origin z) (s.r.e 0) 2 = 2 * s.B * (s.r.e 0 3) ^ 2 := by
  have p : |s.r.e 0 3 - 1| ≤ 0.01 := s.e_range 0 3
  have n : 2 * (s.r.e 0 3) ^ 2 ≠ 0 := mul_ne_zero (by karith) (pow_ne_zero _ (by kshore [p]))
  have g : connection s.r.g (s.r.origin z) (s.r.e 0) =
      connection s.r.g (s.r.origin (0, 0)) (s.r.e 0) := by
    rw [show s.r.origin z = slide z.1 z.2 (s.r.origin (0, 0)) by
      ext i; fin_cases i <;> simp [Kit.origin, slide]]
    exact s.air.shift_conn (s.hall _) _ _ _
  rw [g, mul_comm 2 s.B, mul_assoc]
  exact (div_mul_cancel₀ _ n).symm

/-- At a center, acceleration fits the parabola up to a small
pitch error. -/
theorem bend_err (z) :
    Price (2 * s.p.buffer)
      (-connection s.r.g (s.r.origin z) s.r.v 2 + 2 * s.B * (s.r.v 3) ^ 2) := by
  have h : Flyer.Ready s.p.cost (s.r.origin z, s.r.e 0) := ⟨High.zero, s.e 0⟩
  have g := s.air.fair_spray h
  have v : Price s.p.pitch ((s.r.origin z, s.r.v) - (s.r.origin z, s.r.e 0)) :=
    Price.pair (by simp) s.v_pitch
  have p := ((g.hol.price_sub_disc g.bound (v.high (by karith [s.room])) mem_disc_self v).snd.apply 2)
  change Price _ (-connection s.r.g (s.r.origin z) s.r.v 2 -
    -connection s.r.g (s.r.origin z) (s.r.e 0) 2) at p
  rw [s.bend_eq, sub_neg_eq_add] at p
  have q : Price s.p.pitch (2 * s.B * (s.r.v 3) ^ 2 - 2 * s.B * (s.r.e 0 3) ^ 2) := by
    have d : Price s.p.pitch (s.r.v 3 - s.r.e 0 3) := s.v_pitch.apply 3
    fprice +diff [s.bend_price, d, s.e] with [s.room]
  have t := (p.mono (show 2 * s.p.buffer ≤ _ by karith [s.room])).add (q.mono (by karith [s.room]))
  rwa [add_assoc, add_sub_cancel] at t

def tilt (a : Coord K) :=
  s.r.vel a 2 + 2 * s.B * (s.r.Y a - s.y) * s.r.vel a 3

theorem Y_star (z) : s.r.Y (s.r.star z) = s.y := by
  rw [Kit.Y, s.pos_star]; rfl

theorem tilt_dif (z) :
    difZ s.tilt (s.r.star z) (0, 1) =
      -connection s.r.g (s.r.origin z) s.r.v 2 + 2 * s.B * (s.r.v 3) ^ 2 := by
  have h := s.ode (s.deck_star z)
  have v : HasDifZ s.r.vel (s.r.star z) (0, 1)
      (-connection s.r.g (s.r.pos (s.r.star z)) (s.r.vel (s.r.star z))) := h.snd
  have y : HasDifZ s.r.Y (s.r.star z) (0, 1) (s.r.vel (s.r.star z) 3) := h.fst.apply 3
  refine ((v.apply 2).add
    ((deriv_mul (2 * s.B) (y.sub (.const s.y))).mul (v.apply 3))).difZ.trans ?_
  rw [s.vel_star, s.Y_star, s.pos_star, Pi.neg_apply]; karith

theorem hol_tilt (z) : Hol s.tilt (disc s.p.broad (s.r.star z)) :=
  let v := s.hol_vel z
  let y := (s.hol_pos z).apply 3
  ((v.apply 2).add (((Hol.const (2 * s.B)).mul (y.sub (.const s.y))).mul
    (v.apply 3))).mono (disc_anti (by karith [s.room]))

theorem tilt_loose (ha : s.Loose a) : Price (s.p.fee + s.p.buffer) (s.tilt a) := by
  have e (u) (hu : u ∈ disc s.p.broad (s.pin a)) : Price 0 (s.tilt u) := by
    have w := s.aisle hu
    have y : Price s.p.broad (s.r.Y u - s.y) := (s.pos_region w).2.price
    unfold tilt
    fprice [s.price_vel (s.deck w), s.bend_price, y] with [s.room]
  have t := s.first_order ha (s.hol_tilt _) e
  rw [show s.tilt (s.pin a) = 0 by simp [tilt, pin, s.vel_star, s.Y_star, s.v2], sub_zero,
    pin, s.tilt_dif] at t
  have u := t.add (((s.bend_err (s.peg a.1)).mul ha.2).mono (by karith))
  rwa [sub_add_cancel] at u

/-! ## Secants -/

theorem rel (ha : s.p.wavy s.y a) (hb : s.p.wavy s.y b) (he : a.1 = b.1)
    {p : ℝ} {F : Coord K → K}
    (h : Hol F (disc s.p.broad (s.pin a)))
    (d : ∀ u, s.Loose u → Price p (difZ F u (0, 1))) :
    Chord.Rel p (F b - F a) (b.2 - a.2) := by
  obtain ⟨l, v⟩ := a
  obtain ⟨m, w⟩ := b
  change l = m at he
  subst m
  by_cases t : w = v
  · subst w; exact ⟨0, .zero, by simp⟩
  let D := disc (s.p.fee - s.p.buffer) (0 : K)
  have lv : v ∈ D := by
    rw [show D = disc _ _ from rfl, mem_disc, sub_zero]
    exact ha.2.high (by karith [s.room])
  have lw : w ∈ D := by
    simpa [D, mem_disc] using hb.2.high (show s.p.fee - s.p.buffer < _ by karith [s.room])
  have loose {u} (hu : u ∈ D) : s.Loose (l, u) :=
    ⟨ha.1, by simpa using (mem_disc.mp hu).price⟩
  have g : Hol (fun t => F (l, t)) D :=
    h.comp ((Hol.const l).pair Hol.id) (fun _ hu => s.pin_disc (loose hu))
  obtain ⟨q, e⟩ := exists_exact (sub_ne_zero.mpr t)
  refine ⟨(F (l, w) - F (l, v)) / (w - v), ?_, (div_mul_cancel₀ _ e.ne_zero).symm⟩
  have r : Price (q + p) (F (l, w) - F (l, v)) := by
    refine g.price_sub_disc_of_dir ?_ lw lv
    intro u hu
    have f : HolAt F (l, u) := h.at_disc (s.pin_disc (loose hu))
    rw [(((HasDifZ.const l).pair HasDifZ.id).comp f).difZ,
      show ((0, w - v) : Coord K) = (w - v) • ((0, 1) : Coord K) by apply Prod.ext <;> simp,
      f.difZ_dir_smul]
    exact e.price.smul (d _ (loose hu))
  exact (r.div e.low).mono (by karith)

theorem sec (ha : s.p.wavy s.y a) (hb : s.p.wavy s.y b) (he : a.1 = b.1) :
    Chord.Rel s.p.buffer
      (s.r.Y b - s.r.Y a - s.r.v 3 * (b.2 - a.2)) (b.2 - a.2) := by
  rw [mul_sub, sub_sub_sub_comm]
  apply s.rel ha hb he
    (((s.strip (s.peg a.1)).hol.apply 3).sub ((Hol.const (s.r.v 3)).mul Hol.id.snd))
  intro u hu
  have t : HasDifZ s.r.Y u (0, 1) (s.r.vel u 3) :=
    (s.ode (s.deck (s.aisle (s.pin_disc hu)))).fst.apply 3
  unfold Kit.Y at t
  rw [(t.sub (deriv_mul _ (HasDifZ.id (x := u)).snd)).difZ]
  simpa using (s.vel_loose hu).apply 3

def defect (a : Coord K) :=
  s.r.pos a 2 - s.r.x a.1 + s.B * (s.r.Y a - s.y) ^ 2

theorem hol_defect (z) : Hol s.defect (disc s.p.broad (s.r.star z)) :=
  let p := (s.strip z).hol
  ((p.apply 2).sub (s.hol_x.comp Hol.id.fst (mapsTo_univ _ _))).add
    ((Hol.const s.B).mul (((p.apply 3).sub (.const _)).pow 2))

theorem dif_defect (ha : s.Loose a) :
    difZ s.defect a (0, 1) = s.tilt a := by
  have p := (s.ode (s.deck (s.aisle (s.pin_disc ha)))).fst
  have h : HasDifZ (fun u : Coord K => s.r.x u.1) a (0, 1) 0 := by
    have x : HolAt s.r.x a.1 := ⟨0, s.hol_x⟩
    simpa [difZ_dir_zero] using (HasDifZ.id (x := a) (v := (0, 1))).fst.comp x
  have t := ((p.apply 2).sub h).add
    (deriv_mul s.B (((p.apply 3).sub (.const s.y)).pow 2))
  refine t.difZ.trans ?_
  norm_num [tilt, Kit.pos, Kit.Y, Kit.vel]
  karith

theorem parabola (ha : s.p.wavy s.y a) (hb : s.p.wavy s.y b) (he : a.1 = b.1) :
    Chord.Rel (s.p.fee + s.p.buffer) (s.defect b - s.defect a) (s.r.Y b - s.r.Y a) := by
  obtain ⟨r, p, t⟩ := s.rel ha hb he (s.hol_defect _)
    (fun _ hu => (s.dif_defect hu).symm ▸ s.tilt_loose hu)
  obtain ⟨e, q, g⟩ := s.sec ha hb he
  have v : Low 0 (s.r.v 3 + e) := by zprice [q, s.vy, s.h.buffer_pos]
  exact ⟨_, (p.div v).mono (by karith), by kring +merge [t, g, v.ne_zero]⟩

theorem price_Y (ha : s.p.wavy s.y a) : Price s.p.fee (s.r.Y a - s.y) := by
  obtain ⟨e, q, g⟩ := s.sec (a := (a.1, 0)) ⟨ha.1, .zero⟩ ha rfl
  have u : s.r.Y (a.1, 0) = s.y := by rw [Kit.Y, s.launch (s.h.labels ha.1)]; rfl
  simp only [u, sub_zero] at g
  rw [sub_eq_iff_eq_add.mp g]
  zprice [s.v, q, ha.2, s.h.buffer_pos]

theorem short (ha : s.p.wavy s.y a) : s.p.short s.y (s.r.pos a) := by
  refine ⟨?_, s.price_Y ha⟩
  obtain ⟨e, q, g⟩ := s.parabola (a := (a.1, 0)) ⟨ha.1, .zero⟩ ha rfl
  have u := s.launch (s.h.labels ha.1)
  have y : s.r.Y (a.1, 0) = s.y := by rw [Kit.Y, u]; rfl
  have d : s.defect (a.1, 0) = 0 := by simp [defect, u, y, s.vertex₂]
  rw [d, sub_zero, y, defect] at g
  rw [show s.r.pos a 2 = e * (s.r.Y a - s.y) + s.r.x a.1 - s.B * (s.r.Y a - s.y) ^ 2 by karith [g]]
  zprice [q, s.price_Y ha, s.dx ha.1, s.bend_price, s.h.buffer_pos]

/-- Given target u, match time, axial and Y components by a
wavy point; use a symmetric seed and slide it. -/
theorem match_point (u : Vec K) (hu : s.p.short s.y u) :
    ∃ a, s.p.wavy s.y a ∧ s.r.pos a 0 = u 0 ∧ s.r.pos a 1 = u 1 ∧ s.r.pos a 3 = u 3 := by
  let l := s.r.mark (0, 0)
  have hl : s.p.pure s.y l := by
    change Price _ (s.y - s.y)
    rw [sub_self]; exact .zero
  let a := (l, s.atY (l, u 3))
  have ha : s.p.wavy s.y a := ⟨hl, s.price_atY hl hu.2⟩
  have y : s.r.pos a 3 = u 3 :=
    s.pos_atY (a := (l, u 3)) ⟨s.h.labels hl, hu.2.high s.h.broad_lt_fee⟩
  refine ⟨s.r.slide (u 0 - s.r.pos a 0) (u 1 - s.r.pos a 1) a, ⟨?_, ha.2⟩, ?_⟩
  · change Price _ (a.1 2 + 0 - s.y)
    rw [add_zero]; exact ha.1
  · rw [s.pos_slide (s.deck (s.h.window ha))]
    exact ⟨add_sub_cancel .., add_sub_cancel .., (add_zero _).trans y⟩

theorem wavy {u} (hu : s.p.short s.y u) : s.p.wavy s.y (s.back u) := by
  obtain ⟨a, h, t, z, y⟩ := s.match_point u hu
  have d : Price (2 * s.p.fee) (u - s.r.pos a) := by
    intro i
    have aux {i} (e : s.r.pos a i = u i) : Price (2 * s.p.fee) ((u - s.r.pos a) i) := by
      rw [Pi.sub_apply, e, sub_self]; exact .zero
    fin_cases i
    · exact aux t
    · exact aux z
    · exact hu.1.sub (s.short h).1
    · exact aux y
  have v := s.maps (s.window (s.h.window h)).star
  have e := (s.strip_back _).price (disc_subset v (d.high s.h.broad_lt_two)) v d
  rw [s.back_pos (s.h.window h)] at e
  constructor
  · unfold Pattern.pure
    rw [← sub_add_sub_cancel _ (a.1 2)]
    exact (e.fst.apply 2).add h.1
  · rw [← sub_add_cancel (s.back u).2 a.2]
    exact (e.snd.mono (by karith [s.room])).add h.2

end Setup

/-! ## Assemble the sector -/

def Kit.chordReal (m : Kit ℝ) : Chord ℝ where
  bz := m.bz
  by' := m.by'
  bx := m.bx
  q := m.q
  θ := m.θ
  pos := m.pos
  back := m.backReal
  atY := m.atYReal
  w a := (m.carryReal a).2.1
  pol := m.polReal
  τ := m.proxyReal
  dτ := m.slopeReal
  ht a := Duo.ht (m.screenReal a)

namespace Setup
variable [Zoom] [Loom] (s : Setup) {a : Coord K}

def chord : Chord K where
  bz := s.r.bz
  by' := s.r.by'
  bx := s.r.bx
  q := s.r.q
  θ := s.r.θ
  pos := s.r.pos
  back := s.back
  atY := s.atY
  w := s.w
  pol := s.pol
  τ := s.proxy
  dτ := s.slope
  ht a := Duo.ht (s.Γ a)

theorem Signal.renders {s : Setup} {m} (h : s.Signal m) :
    s.chord.Renders s.p s.y m.chordReal where
  bz := h.bz
  by' := h.by'
  bx := h.bx
  q := h.q
  θ := h.θ
  pos _ ha _ p := h.pos (s.deck ha) p
  back := h.back
  atY := h.atY
  w _ ha _ p := (h.carry ha p).snd.fst
  pol _ ha _ p := h.pol ha p
  τ _ ha _ p := h.proxy (s.patch ha) p
  dτ _ ha _ p := h.slope (s.patch ha) p
  ht _ ha _ p := (s.fresh (s.patch ha)).read_ht (h.screen (s.deck ha) p)

theorem vel (ha : a ∈ s.p.window s.y) : s.chord.vel a = s.r.vel a :=
  s.dif_pos (s.deck ha)

theorem metric (a i j) : s.chord.metric s.p a i j =
    difZ s.r.pos a (Wing.unit i) ⬝ᵥ s.r.g (s.r.pos a) *ᵥ difZ s.r.pos a (Wing.unit j) := by
  rw [Chord.metric, mul_assoc]; rfl

theorem screen : s.chord.screen s.p = s.Γ := by
  funext a; ext i j; exact s.metric _ _ _

theorem pivot_star : (Geo.pivot s.y, 0) = s.r.star (0, 0) := s.pivot.symm

theorem center : s.chord.Center s.p s.y s.k where
  bz := s.bz_range
  bx := s.bx_range
  by_sm := s.by_range
  θ := rfl
  q := s.dir.axial
  center_velocity := by rw [s.pivot_star, s.vel (s.star _)]; exact s.vel_star _
  center_screen := by rw [s.pivot_star, s.screen, s.Γ_star]
  center_pol := by rw [s.pivot_star]; exact s.pol_star _
  center_τ := by rw [s.pivot_star]; exact s.proxy_star _

theorem slides : s.chord.Slides s.p s.y where
  pos_slide ha := s.pos_slide (s.deck ha)
  back_slide := s.back_slide
  atY_slide := s.atY_slide
  w_slide ha t z := congrArg Prod.fst (s.carry_slide ha t z)
  pol_slide := s.pol_slide
  τ_slide ha := s.proxy_slide (s.deck ha)
  dτ_slide ha := s.slope_slide (s.deck ha)
  ht_slide ha t z := congrArg Duo.ht (s.Γ_slide (s.deck ha) t z)

theorem shape : s.chord.Shape s.p s.y s.k where
  short := s.short
  wavy := s.wavy
  price_atY h t := s.price_atY h t
  yaw hu := (s.yaw_price hu).mono (by karith [s.room])
  velocity ha := by rw [s.vel (s.h.window ha)]; exact s.vel_loose (s.loose ha)
  τ_short ha := by rw [s.pivot_star]; exact s.proxy_short ha
  sec := s.sec
  depth ha := by rw [s.vel (s.h.window ha)]; exact s.tilt_loose (s.loose ha)
  parabola := s.parabola

/-! For global lifts it suffices to have some signal (or just the
rendered chord). Holomorphicity doesn't require it. -/

variable {m} (r : s.chord.Renders s.p s.y m)
include r

theorem charted : s.chord.Charted s.p s.y where
  pos_rate := ⟨⟨_, r.pos⟩, fun _ ha => (s.strip _).hol.mono (disc_subset (s.window ha).star)⟩
  back_rate := ⟨⟨_, r.back⟩, fun _ hu => (s.strip_back _).hol.mono (disc_subset (s.region_disc hu))⟩
  atY_rate := ⟨⟨_, r.atY⟩, fun _ ha => (s.strip_hit _).hol.snd.mono (disc_subset (s.target_disc ha))⟩
  launch := s.launch
  label := s.label
  region := s.pos_region
  window := s.back_window
  back_pos := s.back_pos
  pos_back := s.pos_back
  atY_pos := s.atY_pos
  high_atY := s.high_atY
  pos_atY := s.pos_atY
  jac := s.jac_price
  readJac := s.readJac_price
  inverse := s.inverse

theorem ready_chart : s.chord.Ready s.p s.y where
  τ_rate := ⟨⟨_, r.τ⟩, fun _ ha =>
    (s.hol_proxy (s.patch ha)).mono (disc_anti (by karith [s.room]))⟩
  dτ_rate := ⟨⟨_, r.dτ⟩, fun _ ha =>
    (s.hol_slope (s.patch ha)).mono (disc_anti (by karith [s.room]))⟩
  ht_rate := ⟨⟨_, r.ht⟩, fun _ ha =>
    (s.hol_ht (s.patch ha)).mono (disc_anti (by karith [s.room]))⟩
  τ ha := by rw [s.screen]; exact (s.fresh (s.patch ha)).proxy_eq _
  ht _ := by rw [s.screen]; rfl
  dτ _ := rfl
  τ_price ha := s.proxy_price (s.patch ha)
  ht_bound ha := (s.fresh (s.patch ha)).ht_bound
  dτ_bound := s.slope_bound

theorem optic : s.chord.Optic s.p s.y where
  rosen ha i := by
    rw [s.metric, unit3, s.dif_pos (s.deck ha),
      dot_dual (s.close_pos (s.deck ha)).symm, s.rosen (s.deck ha)]
    fin_cases i
    · rfl
    all_goals exact neg_zero
  screen ha := by rw [s.screen]; exact (s.fresh (s.patch ha)).price
  screen_inv ha := by rw [s.screen]; exact (s.fresh (s.patch ha)).inv_price
  time ha := by rw [s.vel ha]; exact s.time (s.deck ha)
  axial ha := by rw [s.vel ha]; exact s.axial_charge (s.deck ha)
  w_rate := ⟨⟨_, r.w⟩, fun _ => s.hol_w⟩
  w_zero _ := s.w0 _
  w_symm := s.w_symm
  w ha := (s.carry_price ha).fst
  dif_w ha := by rw [s.screen]; exact (s.has_w ha).difZ
  pol_rate := ⟨⟨_, r.pol⟩, fun _ => s.hol_pol⟩
  pol := s.pol_price
  ortho ha := by rw [s.screen]; exact s.orthogonal ha
  dif_pol ha := by rw [s.screen]; exact (s.has_pol ha).difZ

theorem safe : s.chord.Safe s.p s.y s.k :=
  ⟨s.center, s.charted r, s.slides, s.optic r, s.ready_chart r, s.shape⟩

end Setup

def input (n : FlyRenderer) (g : Vec ℝ → Mat ℝ) (d : Dial ℝ) (l y k : ℝ) : Kit ℝ :=
  ⟨g, d.χ, d.pi, l, y, k, n.raw g l⟩

def renderer (r : Porch) (n : FlyRenderer) : RayRenderer where
  raw b d l y k := (input n (r.metric b l) d l y k).chordReal

theorem valid [Loom] {r : Porch} {n : FlyRenderer} (hr : r.Valid) (hn : n.Valid) :
    (renderer r n).Valid := by
  intro _ p h y k a q
  obtain ⟨f, hf, w⟩ := hn h.regular h.cost_pos
  let s : Setup := ⟨p, y, k, f, h, a, q, hf⟩
  have fee : 1e6 * p.cost ≤ p.fee := by
    change 1e6 * s.p.cost ≤ s.p.fee
    karith [s.room]
  have signal {g : Hy (Vec ℝ → Mat ℝ)} {d : Hy (Dial ℝ)} {l v j : Hy ℝ}
      (hg : ModelsOn p.b.gPocket g {x | Hall p.cost x})
      (hd : Reads p.d d) (hl : Reads p.ℓ l) (hv : Reads y v) (hj : Reads k j) :
      s.Signal (input n g d l v j) :=
    ⟨hg, hd.χ, hd.pi, hl, hv, hj, w hg hl h.length fee⟩
  refine ⟨s.chord, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := s.air.lifts
    exact s.safe (signal hg (.rep _) (.rep _) (.rep _) (.rep _)).renders
  · intro b d l v j hb hd hl hv hj
    exact (signal (hr.renders h.regular hb hl h.length h.fee_pos fee).metric hd hl hv hj).renders

theorem providesRay [Loom] [Short] : Ray where
  renderer := by
    obtain ⟨r, hr⟩ := Locate.porch
    obtain ⟨n, hn⟩ := Short.renderer
    exact ⟨_, valid hr hn⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.Runway.providesRay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Runway
