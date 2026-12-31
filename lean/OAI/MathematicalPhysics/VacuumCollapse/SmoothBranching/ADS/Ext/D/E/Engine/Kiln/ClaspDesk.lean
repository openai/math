module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspTickets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DEEngineGlideTour
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealFunding

/-!
# Booth reach geometry and clasp assembly criterion

We start proving the geometry needed for the clasp laws. Here we show
that the different descriptions of reach agree. In particular, to
reach a node is to occupy an active seat and be on the node. We check
the aperture too: the reach predicates on booth coordinates did not
mention a shutter at all, but in fact the shutter and desired
aperture conditions hold on the whole Wax spot.

Also in this file: corridors of liftability near reach, and
two directions of path geometry (see Ticket paths below);
ticket moves (link compatibility); dial geometry (including
kept-slot calibration); and clasp assembly from insurance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspDesk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Place Aurora Rotate T.Glide
open scoped ArrayFast ZoomCalc.Tablet

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Zoom] [FrameTheory]
variable {b : Book} {o : Office b}

/-- Package of geometric assumptions in the clasp proofs.
In particular, ties-showing soundness can use admission.
Derived later from honesty. -/
structure Rig (o : Office b) where
  sprite : Sprite b o.g
  assay : Assay
  tests : List Touch.Test
  r : o.a.Record sprite assay tests
  geo : o.toJar.Geometry
  admission {s : Show o.toJar} : s.Sound → s.Admission
  coinage : o.vignette.Coinage
  pane : o.a.Pane
  wide : b.d ≤ o.wide

structure Hours (o : Office b) (e : Age) : Prop where
  sound : (screen o e).Sound
  admits : (screen o e).Admission
  pad : 0 < b.py e.t
  pulse : 0 < b.pp e.t
  pad_le : b.py e.t ≤ b.dayX e.t
  pulse_le : b.pp e.t ≤ b.dayX e.t
  x : b.dayX e.t ≤ 0.2*b.d
  pad_thin : b.py e.t ≤ 0.2*b.d
  pulse_thin : b.pp e.t ≤ 0.2*b.d
  t : b.dayT e.t ≤ 0.2*b.d
  w_x : 1e6*b.w ≤ b.dayX e.t
  w_t : 1e6*b.w ≤ b.dayT e.t
  moderate : (screen o e).widths.Moderate b (screen o e).x

namespace Rig
variable (H : Rig o)
include H

theorem sound {e : Age} (he : e.Valid b) : (screen o e).Sound where
  program := he.program_sound H.r.tariff.f _
  x := Book.dayX_range H.r.tariff.f he.range
  time := Book.dayT_range H.r.tariff.f he.range
  cellar h := by cases h

theorem padPos : 0 < b.pad/2 := by eprice [H.r.tariff.f]
theorem padPulse : 2*b.pad ≤ b.pulse/2 := by eprice [H.r.tariff.f]
theorem pulseBlank : 2*b.pulse ≤ b.blank := by eprice [H.r.tariff.f]
theorem bandThin : b.band ≤ 0.2*b.d := by eprice [H.r.tariff.f]
theorem wThin : 1e6*b.w ≤ 0.8*b.tz := by
  rw [H.r.ready.width, Book.fare]
  eprice [H.r.tariff.f]
theorem tzThin : b.tz ≤ 0.2*b.d := by eprice [H.r.tariff.f]

theorem wBlank : 1e6*b.w ≤ b.blank := by rw [H.r.ready.width, Book.fare]; eprice [H.r.tariff.f]

theorem hours {e : Age} (he : e.Valid b) : Hours o e := by
  have S := H.sound he
  have a := S.program
  have p := H.padPos.trans_le a.pad.1
  have q := a.pad.2.trans (H.padPulse.trans a.pulse.1)
  have r := a.pulse.2.trans (H.pulseBlank.trans S.x.1)
  have x := S.x.2.trans H.bandThin
  have t := S.time.2.trans H.tzThin
  have u : 0 < 1e6*b.w := mul_pos (by norm_num) H.r.tariff.w
  have v := H.wThin.trans (le_trans (by linarith only [u.trans_le H.wThin]) S.time.1)
  have m : b.f / b.page.v 242.22 ≤ b.blank := by eprice [H.r.tariff.f]
  exact ⟨S, H.admission S, p, p.trans_le q, q.trans r, r, x,
    q.trans (r.trans x), r.trans x, t, H.wBlank.trans S.x.1, v,
    ⟨⟨m.trans S.x.1, x⟩, ⟨u.le.trans v, t⟩, ⟨S.x.1, x⟩⟩⟩

variable {c : o.a.Cell} {p q k : KV 4}

theorem window (c : o.a.Cell) : o.a.window c = Glass.window b.d (o.a.lensAt c).y :=
  by rw [H.r.y_eq]

theorem port (h : q ∈ Glass.patch) : (o.a.lensAt c).port q ∈ o.a.window c :=
  H.window c ▸ (H.r.lit c).into h

theorem back (h : k ∈ o.a.window c) : (o.a.lensAt c).back k ∈ Glass.patch :=
  (H.r.lit c).into_back (H.window c ▸ h)

theorem right (h : k ∈ o.a.window c) :
    (o.a.lensAt c).port ((o.a.lensAt c).back k) = k :=
  (H.r.lit c).right (H.window c ▸ h)

end Rig

omit [Request] [Design] [Forecast] [E.Size] [FrameTheory] in section

theorem slide_two (t z k) : slide t z k 2 = k 2 := add_zero _
theorem slide_three (t z k) : slide t z k 3 = k 3 := add_zero _

theorem slide_zero (k) : slide 0 0 k = k := by
  funext i; fin_cases i <;> exact add_zero _

theorem slide_slide (t z t' z' k) :
    slide t' z' (slide t z k) = slide (t+t') (z+z') k := by
  funext i; fin_cases i
  · exact add_assoc ..
  · exact add_assoc ..
  · simp only [Fin.reduceFinMk, slide_two]
  · simp only [Fin.reduceFinMk, slide_three]

theorem slide_win {d y k} (hk : k ∈ Glass.window d y) (t z) : slide t z k ∈ Glass.window d y :=
  ⟨by rw [slide_two]; exact hk.1, by rw [slide_three]; exact hk.2⟩

end

omit [E.Size] [FrameTheory] in section

theorem shutter_eq {k k' : KV 4} (hx : k' 2 = k 2) (hy : k' 3 = k 3)
    (h : b.Shutter k) : b.Shutter k' where
  ap := hy.symm ▸ h.ap
  depth := hx.symm ▸ h.depth
  floor := hx.symm ▸ h.floor

end

omit [FrameTheory] in section

variable {c : o.a.Cell} {q k : KV 4}

theorem fly_win (hk : k ∈ o.a.window c) (v) : b.fly v k ∈ o.a.window c :=
  slide_win hk _ _

theorem slide_node (t z) {n w} :
    o.a.OnNode c (slide t z q) w n ↔ o.a.OnNode c q w n := by
  simp only [Atlas.OnNode, slide_two, slide_three]

theorem valid {p : Pod o.toJar} (hp : p.Right) : p.age.Valid b :=
  Age.wage_valid hp.pos (Nat.le_of_lt_succ p.n.date.isLt) _

end

variable {p : Pod o.toJar}

namespace Rig
variable (H : Rig o)
include H

variable {d : PixelSite} {k q : KV 4}

theorem point {c : o.a.Cell} (hw : k ∈ o.a.window c) (hs : b.Shutter k)
    (eq : b.ann.pocketChart k = d.2.2) :
    o.toJar.Point c d ((o.a.lensAt c).back k) where
  stalls := ⟨H.back hw, by rw [H.right hw]; exact hs⟩
  screen := by rw [Atlas.screen, H.right hw, eq]

variable (hp : p.Right)
include hp

theorem wax (hw : k ∈ o.a.window p.c) (v ξ) :
    p.Wax (p.atBooth v ξ k) ↔
      Price (b.pp p.width) (ξ - o.a.pulse p.c p.n.job) ∧
      o.a.OnNode p.c (o.a.unroll p.c p.n.job ξ (b.fly v k)) (b.py p.width) p.n := by
  have e := (H.r.meter.read p.n.job ξ (fly_win hw v)).pulse (H.hours (valid hp)).pulse_thin
  change _ ↔ Price _ _ ∧ _
  rw [Pod.Wax, Pod.atBooth, Atlas.booth_eq_bench, Atlas.wax_bench, add_comm]
  exact and_congr_left' e.symm

theorem shutter {v ξ} (hw : k ∈ o.a.window p.c) (h : p.Wax (p.atBooth v ξ k)) :
    b.Shutter k := by
  have m := H.r.meter.read p.n.job ξ (fly_win hw v)
  have n := H.hours (valid hp)
  have g := H.geo.layout.born_node p.n hp.works n.pad n.pad_thin ((H.wax hp hw v ξ).mp h).2
  have hs : b.Shutter (b.fly v k) := m.send ▸ shutter_eq (slide_two ..) (slide_three ..) g.1.1.2
  exact shutter_eq (slide_two ..).symm (slide_three ..).symm hs

theorem dial_wax {v ξ} (hw : k ∈ o.a.window p.c) (h : p.Wax (p.atBooth v ξ k)) : dial ξ = ξ :=
  H.geo.atlas.dial (((H.wax hp hw v ξ).mp h).1.high (H.hours (valid hp)).pulse)

theorem entry (hw : k ∈ o.a.window p.c) {v ξ} (h : p.Wax (p.atBooth v ξ k)) :
    p.Reach (o.toJar.field v ξ k) ξ k :=
  ⟨by simpa only [Jar.beat, Jar.field, Jar.ring, sub_add_cancel] using H.dial_wax hp hw h,
    rfl, hw, h⟩

def Located (p : Pod o.toJar) (d) :=
  (screen o p.age).Active d p.c p.n.job ∧
    o.a.OnNode p.c ((o.a.lensAt p.c).back (o.toJar.here p.c d)) (b.py p.width) p.n

theorem on (h : o.toJar.Point p.c d q) :
    p.Reach d (o.toJar.beat d) ((o.a.lensAt p.c).port q) ↔ Located p d := by
  have hw := H.port (c := p.c) h.stalls.1
  have s := H.geo.seating.seated h
  obtain ⟨t, z, e⟩ := s.pen_slide p.n.job
  rw [Located, s.node]
  constructor
  · intro hu
    obtain ⟨r, n⟩ := (H.wax hp hw _ _).mp hu.wax
    exact ⟨⟨s.lit, hp.works, hp.book, s.shutter, s.window, r⟩,
      (slide_node t z).mp (e ▸ n)⟩
  · rintro ⟨a, n⟩
    unfold Jar.pen Jar.booth at e
    exact ⟨rfl, h.screen, hw, (H.wax hp hw _ _).mpr
      ⟨a.slot.pulse, e.symm ▸ (slide_node t z).mpr n⟩⟩

theorem located : p.Reaches d ↔ Located p d := by
  constructor
  · rintro ⟨ξ, k, hu⟩
    refine (H.on hp (H.point hu.win (H.shutter hp hu.win hu.wax) hu.pos)).mp ?_
    rwa [hu.beat, H.right hu.win]
  · intro h
    obtain ⟨q, qh, _⟩ := H.geo.seating.center h.1.lit h.1.slot.window
    exact ⟨_, _, (H.on hp qh).mpr h⟩

theorem active (h : p.Reaches d) : (screen o p.age).Active d p.c p.n.job :=
  ((H.located hp).mp h).1

theorem transver (h : p.Reaches d) (hw : k ∈ o.a.window p.c)
    (eq : b.ann.pocketChart k = d.2.2) :
    p.Reach d (o.toJar.beat d) k :=
  have hs := (H.geo.aperture.lit (H.geo.atlas.here hw)).mp (eq ▸ (H.active hp h).lit)
  H.right hw ▸ (H.on hp (H.point hw hs eq)).mpr ((H.located hp).mp h)

theorem ticket_point {u} (h : p.Ticket u) :
    o.toJar.Point p.c u.1 ((o.a.lensAt p.c).back u.2.2) :=
  H.point h.win (H.shutter hp h.win h.wax) h.pos

theorem seats {u} (h : p.Ticket u) : (o.a.lensAt p.c).back u.2.2 ∈ o.a.Seats p.c := by
  have s := H.geo.seating.seated (H.ticket_point hp h)
  have n := ((H.located hp).mp ⟨_, _, h⟩).2
  have w := H.hours (valid hp)
  exact (H.geo.layout.born_node p.n hp.works w.pad w.pad_thin ((s.node ..).mp n)).1

/-! For the test slip, set vertical parameter to zero,
sky components 0 and 1 zero. -/

abbrev start (z : Booth) : Air := ![0, 0, z.2 1]
abbrev key (p : Pod o.toJar) (z : Booth) := o.a.mark p.c p.n.job (o.a.qs z 0)
abbrev door (p : Pod o.toJar) (z : Booth) := o.a.send p.c (z.2 0) (o.a.qs z 0)

omit hp in
theorem open_door {z} (h : o.a.qs z 0 ∈ Glass.patch) :
    door p z ∈ o.a.window p.c ∧ p.atBooth (start z) (key p z) (door p z) = z := by
  have m := H.r.meter.write p.c p.n.job (z.2 0) h
  refine ⟨m.pocket, ?_⟩
  simp only [door, key, Pod.atBooth, start, Book.fly, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, zero_div, slide_zero]
  rw [Atlas.booth_eq_bench, m.unroll, m.time]
  exact Atlas.bench_qs ..

theorem patch {z} (h : p.Wax z) : o.a.qs z 0 ∈ Glass.patch :=
  h.qs_patch H.r.toVenue hp.works (H.hours (valid hp)).pad.le _

theorem test {z} (h : p.Wax z) : p.Ticket (p.test z) ∧ p.table (p.test z) = z := by
  obtain ⟨w, e⟩ := H.open_door (p := p) (H.patch hp h)
  exact ⟨H.entry hp (ξ := key p z) (v := start z) w (by rwa [e]), e⟩

/-! ## Choke -/

theorem birth : o.a.birth p.c p.n = p.n.date.val := by
  have z := H.r.on_day p.c
  rw [H.r.purpose hp.works] at z
  have k := hp.kind
  generalize p.n = n at z k ⊢
  cases n using Node.cases with
  | root j =>
      cases j
      case loom => exact z.2
      all_goals rcases k with k|k <;> cases k
  | kid => rfl

theorem choke (h : p.Reaches d) : Age.Choke o.a p.n.date.val d.2.2 := by
  have n := ((H.located hp).mp h).2
  obtain ⟨ξ, k, hu⟩ := h
  have pt := H.ticket_point hp (u := (d, ξ, k)) hu
  have hb := H.geo.atlas.here hu.win
  have w := H.hours (valid hp)
  rw [← hu.pos]
  constructor
  · have hp' := (H.geo.layout.born_node p.n hp.works w.pad w.pad_thin
      (((H.geo.seating.seated pt).node ..).mp n)).2.1
    rw [Atlas.cartDay, H.geo.aperture.level hb]
    rwa [H.right hu.win, H.birth hp] at hp'
  · have ap := H.geo.aperture.ap hp.ap (hu.win.2.mono (by linarith only [H.r.tariff.d]))
    refine ⟨b.ann.pocket k, H.geo.aperture.wide hb, rfl, ?_⟩
    change b.dial.Ap _ _ (b.ann.a * (k 3 / b.ann.a))
    rwa [mul_div_cancel₀ _ H.r.tariff.a_low.ne_zero]

theorem vault (h : p.Reaches d) : Vault o d.2.2 := by
  refine ⟨(H.active hp h).lit, fun a => ?_⟩
  have b' := (H.choke hp h).1.high (H.hours (valid hp)).pad
  have g := ((a.add a).add (a.add a)).lt
  rw [abs_one] at g
  have l := ((b'.add b').add (b'.add b')).abs_lt_mon
  rw [mon_zero] at l
  have n : (1 : K) ≤ p.n.date.val := by exact_mod_cast hp.pos
  linarith only [(abs_lt.mp g).2, (abs_lt.mp l).1, n,
    le_max_left (o.a.cartDay d.2.2 - 0.45) 0]

theorem pin : Pin o p where
  right := hp
  choke := H.choke hp
  active := H.active hp
  active_iff := H.located hp
  shutter hu := H.shutter hp hu.win hu.wax
  reach_iff hw := ⟨fun hu => hu.wax, H.entry hp hw⟩
  test := H.test hp
  transver := H.transver hp

end Rig

/-! ## Lift corridors

We test lifts on the seat side at cells via mask descent.
There physical representatives are available, so we do not use a
choice of angle lift in a formula declared liftable. Instead compute
the yaw on that representative before identifying it with yaw modulo
integers. We use strict collars near the pulse, where dial itself is
liftable. We test lifts on the booth side similarly, with
a slightly wider spatial and pulse spot.
-/

variable {D R : Type} [Reps D R] {U : Set D}

omit [Request] [Design] [Forecast] [E.Size] [FrameTheory] in section

theorem dial_eq {x y} (h : IntK (x-y)) : dial x = dial y := by
  have step {x y} (h : IntK (x-y)) : x-y+y.floor ≤ x.floor :=
    (h.add (.floor _)).le_floor_iff.mpr (by linarith only [y.floor_le])
  have g : IntK (y-x) := neg_sub x y ▸ h.neg
  unfold dial
  linarith only [step h, step g]

theorem smallDial {x y : K} (h : High 0 (x-y)) (e : y ∈ Set.Icc (0.2 : K) 0.3) :
    x ∈ Set.Icc (0.1 : K) 0.9 := by
  have g := ((Price.ofNat 10).mul_high h).abs_lt_mon
  simp only [zero_add, mon_zero] at g
  obtain ⟨g₁, g₂⟩ := abs_lt.mp g
  constructor <;> linarith only [g₁, g₂, e.1, e.2]

theorem collar {A S : Type} [Zero A] [Reps A S] {f : D → A} {x : D → K} {u v : ℝ}
    (hu : DetectOn U (fun i => High u (x i))) (hv : DetectOn U (fun i => ¬ Price v (x i)))
    (e : u < v) (hs : ∀ i ∈ U, f i ≠ 0 → Price v (x i))
    (hf : LiftsOn f {i | i ∈ U ∧ High u (x i)}) : LiftsOn f U :=
  LiftsOn.glue₂ hu hv (fun _ _ => or_iff_not_imp_right.mpr fun h => (not_not.mp h).high e)
    hf ((LiftsOn.const 0).congr fun _ hi => (not_ne_iff.mp (mt (hs _ hi.1) hi.2)).symm)

theorem edge {A S : Type} [Zero A] [Reps A S] {f : D → A} {x : D → K} {u v : ℝ}
    (h : LiftsOn x U) :
    u < v → (∀ i ∈ U, f i ≠ 0 → Price v (x i)) →
    LiftsOn f {i | i ∈ U ∧ High u (x i)} → LiftsOn f U :=
  collar (.high h _) (.not_price h _)

end

omit [E.Size] [FrameTheory] in
theorem lifts_fly {v k} (hv : LiftsOn v U) (hk : LiftsOn k U) :
    LiftsOn (fun i => b.fly (v i) (k i)) U := by
  simp only [Book.fly, div_eq_mul_inv]
  refine hk.add (.pi ?_)
  intro j
  fin_cases j
  · exact ((hv.apply 0).mul (.const _)).mul (.const _)
  · exact ((hv.apply 1).mul (.const _)).mul (.const _)
  · exact .const _
  · exact .const _

def bell (o : Office b) (d : PixelSite) (k) :=
  d.2.1 + o.a.lamp.χ (b.fly d.1 k)

namespace Rig
variable (H : Rig o)
include H

theorem beat {d : PixelSite} {k} (hs : b.Shutter k)
    (hx : b.ann.pocketChart k = d.2.2) :
    o.toJar.beat d = dial (bell o d k) :=
  dial_eq (by rw [bell, add_sub_add_left_eq_sub, ← hx]; exact H.geo.seating.yaw _ hs)

theorem touch (hp : p.Right) {d ξ k} (hw : k ∈ o.a.window p.c)
    (hx : b.ann.pocketChart k = d.2.2) (hb : dial (bell o d k) = ξ)
    (h : p.Reaches d ∨ p.Wax (p.atBooth d.1 ξ k)) :
    p.Reach d ξ k := by
  rcases h with h | h
  · have hu := H.transver hp h hw hx
    rwa [(H.beat (H.shutter hp hw hu.wax) hx).trans hb] at hu
  · exact ⟨(H.beat (H.shutter hp hw h) hx).trans hb, hx, hw, h⟩

theorem lifts_chi {v k} (hv : LiftsOn v U) (hk : LiftsOn k U) :
    LiftsOn (fun i => o.a.lamp.χ (b.fly (v i) (k i))) U :=
  (LiftsOn.const _).mul ((lifts_fly hv hk).post H.r.clear.lifts)

theorem lifts_cart {c : D → o.a.Cell} {k} (hk : LiftsOn k U)
    (hw : ∀ i ∈ U, k i ∈ o.a.window (c i)) :
    LiftsOn (fun i => b.ann.pocketChart (k i)) U :=
  H.geo.aperture.cart.comp hk fun _ hi => H.geo.atlas.here (hw _ hi)

theorem lifts_booth {c : D → o.a.Cell} {j : D → Job b.page} {v ξ k}
    (hc : LiftsOn c U) (hj : LiftsOn j U) (hv : LiftsOn v U)
    (hξ : LiftsOn ξ U) (hk : LiftsOn k U)
    (hw : ∀ i ∈ U, k i ∈ o.a.window (c i)) :
    LiftsOn (fun i => o.a.booth (c i) (j i) (ξ i) (b.fly (v i) (k i)) (v i 2)) U := by
  have x := hc.pair (hj.pair (hξ.pair (lifts_fly (b := b) hv hk)))
  have q := H.r.view.unroll.comp x fun i hi => fly_win (hw i hi) _
  refine LiftsOn.pair (.pi ?_) (.pi ?_)
  · intro i
    fin_cases i
    · exact (q.apply 1).sub ((LiftsOn.const _).mul (q.apply 0))
    · exact q.apply 2
    · exact q.apply 3
  · intro i
    fin_cases i
    · exact x.post H.r.view.time
    · exact hv.apply 2

/-! ### Seat side -/

variable {σ R' : Type} [Reps σ R'] {p : σ → Pod o.toJar} {n}
  (C : Coil o n p)
include C

omit H [FrameTheory] in
theorem job : Lifts (fun s => (p s).n.job) := by
  simp only [C.node]
  exact .const _

section
variable (f : σ → PixelSite → KM)
  (hs : ∀ s d, f s d ≠ 0 → (p s).Reaches d)
  (hf : ∀ {D S : Type} [Reps D S] {U : Set D} {s u z}, Pass o p U s u z →
    LiftsOn (fun i => f (s i) (u i).1) U)
include hs hf

theorem on_window {s d k} (h : LiftsOn s U) (hd : LiftsOn d U)
    (hk : LiftsOn k U) (hw : ∀ i ∈ U, k i ∈ o.a.window (p (s i)).c)
    (hx : ∀ i ∈ U, b.ann.pocketChart (k i) = (d i).2.2) :
    LiftsOn (fun i => f (s i) (d i)) U := by
  let ξ i := dial (bell o (d i) (k i))
  let V := {i | i ∈ U ∧ High 0 (ξ i - o.a.pulse (p (s i)).c (p (s i)).n.job)}
  have sub : V ⊆ U := fun _ hi => hi.1
  have hc := h.post C.cell
  have hj := h.post (job C)
  have hb := hd.snd.fst.add (H.lifts_chi hd.fst hk)
  have batch := hc.pair (hj.pair hb)
  have e : 0 < b.pulse/2 := H.padPos.trans_le
    ((by linarith only [H.padPos] : b.pad/2 ≤ 2*b.pad).trans H.padPulse)
  refine collar
    ((H.geo.atlas.in_dial 0 le_rfl).comp batch (Set.mapsTo_univ ..))
    ((H.geo.atlas.out_dial _ e).comp batch (Set.mapsTo_univ ..)) e ?_ ?_
  · intro i hi hn
    have hp := C.right (s i)
    have hu := H.transver hp (hs _ _ hn) (hw _ hi) (hx _ hi)
    have eq : o.toJar.beat (d i) = ξ i := H.beat ((H.pin hp).shutter hu) (hx _ hi)
    have price := ((H.active hp (hs _ _ hn)).slot.pulse).mono
      (H.sound (valid hp)).program.pulse.1
    rw [eq] at price
    exact price
  · have x : LiftsOn ξ V := H.geo.atlas.lifts_dial.comp (hb.mono sub) fun i hi =>
      smallDial hi.2 (H.r.pulse _ _)
    exact hf {
      slot := h.mono sub
      slip := (hd.mono sub).pair (x.pair (hk.mono sub))
      booth := H.lifts_booth (hc.mono sub) (hj.mono sub) (hd.fst.mono sub) x
        (hk.mono sub) fun _ hi => hw _ hi.1
      here := fun _ hi hh =>
        ⟨H.touch (C.right _) (hw _ hi.1) (hx _ hi.1) rfl hh, rfl⟩
    }

theorem seat_pass : Lifts (Function.uncurry f) := by
  obtain ⟨a, g, hg⟩ := H.geo.mask
  let F (i : σ × Air × K) (X) := f i.1 (i.2.1, i.2.2, X)
  suffices h : LiftsOn (Function.uncurry F) (Set.univ ×ˢ Set.univ) from
    h.comp ((LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.fst)).pair
      LiftsOn.id.snd.snd.snd) fun _ _ => ⟨trivial, trivial⟩
  apply hg.descent (useCell := fun i c => (p i.1).c = c)
  · exact (LiftsOn.id.fst.fst.post C.cell).eq LiftsOn.id.snd
  · intro i _ X hn
    obtain ⟨ξ, k, t⟩ := hs _ _ hn
    have t : (p i.1).Ticket ((i.2.1, i.2.2, X), ξ, k) := t
    have s := H.ticket_point (C.right _) t
    refine ⟨_, rfl, _, s.stalls.1, s.screen, ?_⟩
    rw [hg.nest s.stalls.1 (by rw [hg.one (H.seats (C.right _) t)]; exact one_ne_zero)]
    exact one_ne_zero
  · apply H.on_window C f hs hf LiftsOn.id.fst.fst
      (D := (σ × Air × K) × o.a.Cell × KV 4)
      (d := fun z => (z.1.2.1, z.1.2.2, o.a.screen z.2.1 z.2.2))
      (k := fun z => (o.a.lensAt z.2.1).port z.2.2)
    · exact LiftsOn.id.fst.snd.fst.pair (LiftsOn.id.fst.snd.snd.pair
        (H.geo.atlas.lifts_screen.comp LiftsOn.id.snd fun _ hi => ⟨trivial, hi.2.2⟩))
    · exact H.r.view.port.comp LiftsOn.id.snd fun _ hi => ⟨trivial, hi.2.2⟩
    · exact fun _ hi => hi.2.1 ▸ H.port hi.2.2
    · exact fun _ _ => rfl

end

/-! ### Booth side -/

omit C in
theorem door_ticket {p : Pod o.toJar} (hp : p.Right) {z}
    (hq : o.a.qs z 0 ∈ Glass.patch) (hv : High (b.clock + b.pulse/4) (z.1 0))
    {d : PixelSite} (h₁ : d.1 = start z)
    (hx : b.ann.pocketChart (door p z) = d.2.2) (hb : bell o d (door p z) = key p z)
    (h : p.Reaches d ∨ p.Wax z) :
    p.Ticket (d, key p z, door p z) ∧ p.table (d, key p z, door p z) = z := by
  obtain ⟨w, e⟩ := H.open_door (p := p) hq
  have g := H.r.meter.write p.c p.n.job (z.2 0) hq
  have bnd := H.hours (valid hp)
  have pos : 0 < b.pulse/4 := by linarith only [H.padPos, H.padPulse]
  have le : b.pulse/4 ≤ 0.2*b.d :=
    le_trans ((show b.pulse/4 ≤ b.pulse/2 by linarith only [pos]).trans
      bnd.sound.program.pulse.1) bnd.pulse_thin
  have q := (g.pulse le).mpr (by
    change Price _ (vert _ _)
    rw [Atlas.vert_qs]; exact hv.price)
  rw [← h₁] at e
  refine ⟨H.touch hp w hx ?_ ?_, e⟩
  · rw [hb]
    exact H.geo.atlas.dial (q.high pos)
  · rwa [e]

theorem booth_pass {A S : Type} [Zero A] [Reps A S] (f : σ → Booth → A)
    (hs : ∀ s z, f s z ≠ 0 → (p s).Wax z)
    (hf : ∀ {D T : Type} [Reps D T] {U : Set D} {s u z}, Pass o p U s u z →
      LiftsOn (fun i => f (s i) (z i)) U) :
    Lifts (Function.uncurry f) := by
  have wax (i : σ × Booth) (hn : Function.uncurry f i ≠ 0) :=
    (Atlas.wax_iff ..).mp (hs _ _ hn)
  have px : Lifts (fun s => o.a.x (p s).c (p s).n) := by
    simp only [C.node]
    exact (C.cell.post H.r.read.x).apply n
  have py : Lifts (fun s => o.a.s (p s).c (p s).n) := by
    simp only [C.node]
    exact (C.cell.post H.r.read.s).apply n
  have w s := H.sound (valid (C.right s))
  have w₁ : b.clock + b.pulse/4 < b.pulse/2 + b.clock := by
    linarith only [H.padPos, H.padPulse]
  refine edge (LiftsOn.id.snd.fst.apply 0) w₁
    (fun i _ hn => (wax i hn).1.mono (add_le_add (w i.1).program.pulse.1 le_rfl)) ?_
  refine edge ((LiftsOn.id.snd.fst.apply 1).sub (LiftsOn.id.fst.post px)) H.padPos
    (fun i _ hn => (wax i hn).2.1.mono (w i.1).program.pad.1) ?_
  refine edge ((LiftsOn.id.snd.fst.apply 2).sub (LiftsOn.id.fst.post py)) H.padPos
    (fun i _ hn => (wax i hn).2.2.mono (w i.1).program.pad.1) ?_
  suffices ∀ V : Set (σ × Booth), (∀ i ∈ V, o.a.qs i.2 0 ∈ Glass.patch) →
      (∀ i ∈ V, High (b.clock + b.pulse/4) (i.2.1 0)) → LiftsOn (Function.uncurry f) V by
    refine this _ (fun i hi => ?_) fun _ hi => hi.1.1.2
    have h := (H.r.turf (C.right i.1).works).center (n := (p i.1).n) rfl
    refine ⟨?_, ?_⟩
    · change Price 0 (i.2.1 1)
      rw [← sub_add_cancel (i.2.1 1) (o.a.x (p i.1).c (p i.1).n)]
      exact hi.1.2.price.add (h.apply 2)
    · change Price 0 (i.2.1 2)
      rw [← sub_add_cancel (i.2.1 2) (o.a.s (p i.1).c (p i.1).n)]
      exact hi.2.price.add (h.apply 3)
  intro V patch hv
  have s : LiftsOn Prod.fst V := LiftsOn.id.fst
  have z : LiftsOn Prod.snd V := LiftsOn.id.snd
  have a : LiftsOn (fun i => start i.2) V := by
    refine .pi ?_; intro j
    fin_cases j
    · exact .const _
    · exact .const _
    · exact z.snd.apply 1
  have q : LiftsOn (fun i => o.a.qs i.2 0) V := by
    refine .pi ?_; intro j
    fin_cases j
    · exact .const _
    · exact (z.fst.apply 0).add (.const _)
    · exact z.fst.apply 1
    · exact z.fst.apply 2
  have ξ : LiftsOn (fun i => key (p i.1) i.2) V :=
    H.r.view.mark.comp ((s.post C.cell).pair ((s.post (job C)).pair q))
      fun _ hi => ⟨trivial, trivial, patch _ hi⟩
  have k : LiftsOn (fun i => door (p i.1) i.2) V :=
    H.r.view.send.comp ((s.post C.cell).pair ((z.snd.apply 0).pair q))
      fun _ hi => ⟨trivial, trivial, patch _ hi⟩
  have x := H.lifts_cart k fun i hi => (H.open_door (p := p i.1) (patch _ hi)).1
  exact hf {
    slot := s
    booth := z
    slip := (a.pair ((ξ.sub (H.lifts_chi a k)).pair x)).pair (ξ.pair k)
    here := fun _ hi => H.door_ticket (C.right _) (patch _ hi) (hv _ hi) rfl rfl (sub_add_cancel ..)
  }

theorem gate : Gateway o p := ⟨H.seat_pass C, H.booth_pass C⟩

theorem liftWord {x} (hx : Lifts x) (r) :
    Lifts (fun s => ((p s).stem r (x s)).word) :=
  have k := (C.cell.post H.r.read.lane).apply r.node.job
  have y := hx.linear
    ({ r.put with map_smul' := fun _ _ => r.put_smul .. } : _ →ₗ[K] Slate b.page K)
  have e := y.linear rect
  (e.pair (k.smul e)).pair (y.linear Slate.copy)

theorem liftFees {s u} (hs : LiftsOn s U) (hu : LiftsOn u U)
    (ht : ∀ i ∈ U, (p (s i)).Ticket (u i)) :
    LiftsOn (fun i => faceValue b (p (s i)).phase (u i)) U ∧
      ∀ {x}, Lifts x → ∀ r, LiftsOn (fun i => faceValue b
        ((p (s i)).phaseTT r (x (s i))) (u i)) U := by
  have c := hs.post C.cell
  have j := hs.post (job C)
  have g := (hs.post C.cash).mul (LiftsOn.const b.mz)
  have t := hu.snd.fst.pair (lifts_fly (b := b) hu.fst.fst hu.snd.snd)
  have a := H.r.view.bar.comp (c.pair (j.pair (g.pair t))) fun _ hi =>
    fly_win (ht _ hi).win _
  exact ⟨a.phase, fun hx r => (a.add (H.r.view.note.comp
    (c.pair ((LiftsOn.const r).pair ((hs.post hx).pair t))) fun _ hi =>
      fly_win (ht _ hi).win _)).phase⟩

end Rig

/-! ## Spoken seats -/

omit [E.Size] [Zoom] [FrameTheory] in
theorem wing_job {m : Menu} {r : Ray m} {n} (h : r ∈ (n : Node m).wing) :
    r.node.job = n.job := by
  rcases h with rfl|⟨a, h⟩
  · rfl
  cases n using Node.cases <;> cases h
  rfl

omit [FrameTheory] in
theorem replete {e : Age} (he : e.stage = .late) : (screen o e).Replete :=
  ⟨he, ite_eq_left he⟩

omit [FrameTheory] in
theorem allows (p : Pod o.toJar) : (screen o p.age).program.Allows p.n :=
  .inr (.inr (Nat.lt_succ_self _))

namespace Rig
variable (H : Rig o) (hp : p.Right)
include H hp

theorem no_delay : (screen o p.age).program.delay p.n.job = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have s := (H.sound (valid hp)).program
  have k := (s.delay h).1
  have e : p.n.kind = p.n.job.kind := congrArg Node.kind (s.root_of_delay (allows p) h)
  rw [← e] at k
  have a := hp.kind
  rcases k with k|k <;> rw [k] at a <;> rcases a with _|_ <;> contradiction

theorem nonempty : ∃ d, p.Reaches d := by
  let z : Booth := (o.a.middle p.c p.n, 0)
  have w : p.Wax z := fun i =>
    show Price _ (o.a.middle p.c p.n i - o.a.middle p.c p.n i) by
      rw [sub_self]; exact Price.zero
  exact ⟨_, _, _, (H.test hp w).1⟩

theorem base {d} (h : p.Reaches d) : Spot o p.age d 0 :=
  ⟨.zero, (H.hours (valid hp)).admits.affordable.zero d, H.vault hp h⟩

variable {r x} (t : p.Title r x)
include t

theorem speaks {d} (h : p.Reaches d) : (screen o p.age).Speaks d (p.stem r x) := by
  obtain ⟨a, n⟩ := (H.located hp).mp h
  have eq : (p.stem r x).job = p.n.job := wing_job t.wing
  refine ⟨eq.symm ▸ a, t.visible, t.ne, eq.symm ▸ t.budget, ?_⟩
  have g := (H.hours (valid hp)).admits.grammar
  have w := (g.wing a ⟨rfl, allows p, n⟩).1
  rw [eq]
  exact (Set.ext_iff.mp w r).mpr t.wing

theorem channel_ray : channel (p.stem r x).code = .ray r := by
  obtain ⟨_, h⟩ := H.nonempty hp
  have q := (H.hours (valid hp)).admits.grammar.read (H.speaks hp t h)
  rw [channel, ite_eq_right q.ne, ite_eq_left q.single, q.point]

theorem coin_ray {d} (h : p.Reaches d) :
    coin o d.2.2 (p.stem r x).code = o.a.coin p.c r x := by
  rw [coin, H.channel_ray hp t]
  exact (H.coinage.speaks (H.sound (valid hp)) (H.speaks hp t h)).1

variable [Wire]

omit hp in
theorem int_word : CartInt (p.stem r x).word := by
  have y : CartInt (r.put x) := (Wire.law.int_slate _).mpr fun s i => by
    rw [Ray.put_apply]
    split
    · exact (t.budget.cap r).int i
    · exact .zero
  exact cartInt_prod.mpr ⟨Wire.law.int_wire (H.r.int ..) y, Wire.law.int_copy y⟩

theorem row : Row o p r x where
  title := t
  int := H.int_word t
  ray := H.channel_ray hp t
  spot h := ⟨H.int_word t,
    (H.hours (valid hp)).admits.affordable.entry (H.speaks hp t h).entry (replete rfl),
    H.vault hp h⟩
  coin := H.coin_ray hp t
  neg := by
    simp [Stem.word, Stem.code, Stem.page, Stem.job, Stem.c, Stem.r, Stem.x]

end Rig

end

/-!
## Ticket paths

We prove that, on reach, weather poses exactly test the necessary
booth widths, and vice versa via test seats. There is also one free
axial parameter. Along a pose we control it sufficiently for the
axial phase at all offsets participating in this transaction.

* Use meter readout along a pose: the vertical variable gains clock
  width, and axial change of parameter (converted by `ax`) keeps
  the passive width.
* Converse by meter writing with vertical-origin parameter fixed at
  zero.
* Combine with the curtain law to price the oscillator discrepancy.
-/

section

open ZoomCalc Place Aurora Rotate T.Glide
open scoped ArrayFast ZoomCalc.Tablet

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Zoom] [FrameTheory]
variable {b : Book} {o : Office b}

variable {p : Pod o.toJar}

open G.Wx
abbrev day (o : Office b) (e : Age) := (screen o e).day

omit [FrameTheory] in
theorem width (e) {k} (h : b.Shutter k) :
    (day o e).width k =
      ![b.dayT e.t, b.dayT e.t, 2*b.d + b.dayX e.t, b.d + b.dayX e.t] := by
  have h := kappa_of_price b.yr h.depth
  have eq : (day o e).ang + (day o e).radial (k 2) = 2*b.d + b.dayX e.t := by
    change b.d + b.dayX e.t + kappa _ _ / 2 = _
    rw [h]; change _ + 2*b.d/2 = _; ring
  rw [Scope.width, eq]
  rfl

theorem Rig.pane_width (H : Rig o) {e : Age} (he : e.Valid b)
    {v k} (h : Probe b.ann (day o e) v k) (hs : b.Shutter (k 0)) :
    Set.MapsTo k delta (box (Atlas.paneWidth b) (k 0)) := by
  intro t ht
  have r := h.move ht
  rw [width e hs] at r
  have w : 10000*b.w ≤ 1e6*b.w := by linarith only [H.r.tariff.w]
  have wx := w.trans (H.hours he).w_x
  have wt := w.trans (H.hours he).w_t
  refine mem_box.mpr fun i => (mem_box.mp r i).mono ?_
  fin_cases i
  · exact wt
  · exact wt
  · exact add_le_add le_rfl wx
  · exact add_le_add le_rfl wx

abbrev postSky (b : Book) (u : StubSlip) := b.fly u.1.1 u.2.2
abbrev unspool (o : Office b) (p : Pod o.toJar) (u : StubSlip) :=
  o.a.unroll p.c p.n.job u.2.1 (postSky b u)

structure Trail (o : Office b) (p : Pod o.toJar) (u : K → StubSlip) : Prop where
  tk ⦃t⦄ : t ∈ delta → p.Ticket (u t)
  probe : Probe b.ann (day o p.age) (fun t => (u t).1.1) (fun t => (u t).2.2)
  pulse : Arc (fun t => (u t).2.1)
  p_move ⦃t⦄ : t ∈ delta → High (b.dayX p.width) ((u t).2.1 - (u 0).2.1)

variable {u : K → StubSlip}

omit [FrameTheory] in
theorem Trail.zoom (h : Trail o p u) : zoom o p.age (fun t => (u t).1) := by
  refine ⟨_, _, _, h.probe, h.pulse, fun _ ht => mem_disc.mpr (h.p_move ht), ?_⟩
  intro t ht
  refine ⟨rfl, (h.tk ht).pos.symm, ?_⟩
  rw [← (h.tk ht).beat, Jar.beat, dial]
  convert IntK.floor ((u t).1.2.1 + o.yaw (u t).1.1 (u t).1.2.2) using 1
  abel

omit [FrameTheory] in
theorem Trail.sky (h : Trail o p u) : Arc (fun t => postSky b (u t)) := by
  simp only [postSky, Book.fly, div_eq_mul_inv]
  have v := h.probe.fair.arc
  refine h.probe.arc.add ?_
  intro i
  fin_cases i
  · exact ((v.apply 0).mul (.const _)).mul (.const _)
  · exact ((v.apply 1).mul (.const _)).mul (.const _)
  · exact .const _
  · exact .const _

omit [FrameTheory] in
theorem Trail.week (h : Trail o p u) (hs : b.Shutter (u 0).2.2)
    {t} (ht : t ∈ delta) :
    postSky b (u t) ∈ box ![b.dayT p.width, b.dayT p.width, 2*b.d + b.dayX p.width,
      b.d + b.dayX p.width] (postSky b (u 0)) := by
  have r := h.probe.move ht
  rw [width _ hs] at r
  simp only [postSky, Book.fly]
  refine mem_box.mpr fun i => ?_
  fin_cases i
  · change High _ (slide _ _ _ 0 - slide _ _ _ 0)
    have rfl₀ : ∀ t z k, slide t z k 0 = k 0 + t := fun _ _ _ => rfl
    rw [rfl₀, rfl₀]
    rw [add_sub_add_comm, ← sub_div, ← sub_div]
    exact (mem_box.mp r 0).add (h.probe.fair.time ht)
  · change High _ (slide _ _ _ 1 - slide _ _ _ 1)
    have rfl₀ : ∀ t z k, slide t z k 1 = k 1 + z := fun _ _ _ => rfl
    rw [rfl₀, rfl₀]
    rw [add_sub_add_comm, ← sub_div, ← sub_mul]
    exact (mem_box.mp r 1).add (h.probe.fair.axis ht id)
  · change High _ (slide _ _ _ 2 - slide _ _ _ 2)
    rw [slide_two, slide_two]
    exact mem_box.mp r 2
  · change High _ (slide _ _ _ 3 - slide _ _ _ 3)
    rw [slide_three, slide_three]
    exact mem_box.mp r 3

namespace Rig
variable (H : Rig o)
include H

structure Step (o : Office b) (p : Pod o.toJar) (q : K → KV 4) (f : K → K)
    (t : K) : Prop where
  pulse : High (b.dayX p.width + b.clock) (vert o.a (q t) - vert o.a (q 0))
  x : High (b.dayX p.width) (q t 2 - q 0 2)
  y : High (b.dayX p.width) (q t 3 - q 0 3)
  time : High (b.dayT p.width) (f t - f 0)
  ax : High (b.dayT p.width) (o.a.ax p.c * (q t 0 - q 0 0))

theorem pen_arc (h : Trail o p u) : Arc (fun t => unspool o p (u t)) := by
  have v := (H.r.meter.hol_unroll p.c p.n.job).arc (h.pulse.pair h.sky)
    fun _ ht => ⟨trivial, fly_win (h.tk ht).win _⟩
  exact v

variable (hp : p.Right) (h : Trail o p u)
include hp h

omit h in
theorem pulse_wide : 0 ≤ b.dayX p.width + b.clock :=
  have w := H.hours (valid hp)
  add_nonneg (w.pad.le.trans w.pad_le) (by eprice [H.r.tariff.f])

theorem step {t} (ht : t ∈ delta) :
    Step o p (fun i => unspool o p (u i))
      (fun i => o.a.time p.c p.n.job (u i).2.1 (postSky b (u i))) t := by
  have w := H.hours (valid hp)
  have rd (i) (hi : i ∈ delta) :=
    H.r.meter.read p.n.job (u i).2.1 (fly_win (h.tk hi).win (u i).1.1)
  have g := H.r.meter.gauge (rd t ht) (rd 0 zero_mem_delta) w.x
  have gt := H.r.meter.gauge (rd t ht) (rd 0 zero_mem_delta) w.t
  have pulse : High (b.dayX p.width + b.clock) (vert o.a (unspool o p (u t)) -
      vert o.a (unspool o p (u 0))) := by
    rw [add_comm]; exact g.pulse.mp (h.p_move ht)
  have r := mem_box.mp (h.week ((H.pin hp).shutter (h.tk zero_mem_delta)) ht)
  have xy := g.spatial.mp ⟨r 2, r 3⟩
  have f := gt.fibers (pulse.price.mono (H.pulse_wide hp))
  exact ⟨pulse, xy.1, xy.2, f.1.mp (r 0), f.2.mp (r 1)⟩

theorem walk : (b.checks p.width).walk (fun t => p.table (u t)) := by
  have q := H.pen_arc h
  have v := (H.r.meter.hol_time p.c p.n.job).arc (h.pulse.pair h.sky)
    fun _ ht => ⟨trivial, fly_win (h.tk ht).win _⟩
  constructor
  · intro i
    fin_cases i
    · exact ⟨(q.apply 1).sub ((Arc.const _).mul (q.apply 0)),
        fun _ ht => (H.step hp h ht).pulse⟩
    · exact ⟨q.apply 2, fun _ ht => (H.step hp h ht).x⟩
    · exact ⟨q.apply 3, fun _ ht => (H.step hp h ht).y⟩
  · intro i
    fin_cases i
    · exact ⟨v, fun _ ht => (H.step hp h ht).time⟩
    · exact ⟨h.probe.fair.arc.apply 2, fun _ ht => h.probe.fair.pass ht⟩

end Rig

/-! ## Leg fees -/

omit [E.Size] [FrameTheory] in section
variable (a : Atlas b) (c : a.Cell) {r : Ray b.page} {x}

theorem theme (t : r.Visible x) (ξ k) :
    a.theme c (r.put x) ξ k = a.note c r x ξ k := by
  rw [Atlas.theme, Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
  · rw [Ray.put_apply, ite_eq_left rfl, t.eq]
  · intro s _ ne
    rw [Ray.put_apply, ite_eq_right ne, Atlas.note, zero_dotProduct]

theorem toll (t : r.Visible x) : a.toll c (r.put x) = a.coin c r x := by
  rw [Atlas.toll, Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
  · rw [Ray.put_apply, ite_eq_left rfl, t.eq]
  · intro s _ ne
    rw [Ray.put_apply, ite_eq_right ne, Atlas.coin, zero_dotProduct]

theorem theme_zero (ξ k) : a.theme c 0 ξ k = 0 := by simp [Atlas.theme, Atlas.note]

end

omit [FrameTheory] in
theorem fee_bar (p : Pod o.toJar) (ξ k) :
    p.phase ξ k =
      p.ζ*b.cashUnit * (o.a.ax p.c * o.a.unroll p.c p.n.job ξ k 0) := by
  unfold Pod.phase Atlas.bar Touch.Chart.frequency Atlas.ax Book.cashUnit Glass.C
  ring

namespace Rig
variable (H : Rig o) (hp : p.Right)
include H hp

/-! We quote the curtain law on the actual moving pocket.
Oscillator **excluding** axial offset. -/

theorem match_theme {e y} {v} (h : p.Ticket v)
    (g : (screen o p.age).Entry v.1 p.c p.n.job e y) :
    KC.phase (o.a.theme p.c y (o.toJar.beat v.1) (o.toJar.here p.c v.1)) =
      KC.phase (o.a.theme p.c y v.2.1 (postSky b v)) := by
  have f := (H.hours (valid hp)).admits.payable.curtain g
  rw [← h.beat]
  apply f.theme (fly_win h.win _)
  rw [H.geo.aperture.fly (H.geo.atlas.here h.win), h.pos]

theorem ray_entry {d r x} (h : p.Reaches d) (t : p.Title r x) :
    (screen o p.age).Entry d p.c p.n.job (p.stem r x).code (r.put x) := by
  have e := (H.speaks hp t h).entry
  rw [show (p.stem r x).job = p.n.job from wing_job t.wing] at e
  exact e

variable (h : Trail o p u)
include h

theorem repay {e y} (g : ∀ d, p.Reaches d → (screen o p.age).Entry d p.c p.n.job e y)
    (x : Price (-b.dayT p.width) (Slate.cash y * b.cashUnit)) :
    Arc (fun t => (screen o p.age).dye (u t).1 (e, Slate.copy y) *
      KC.phase (o.a.theme p.c y (u t).2.1 (postSky b (u t)))) := by
  have G i hi := g _ ⟨_, _, h.tk (t := i) hi⟩
  have f := (H.hours (valid hp)).admits.payable.curtain (G 0 zero_mem_delta)
  refine (f.ratio (H.no_delay hp) x h.zoom zero_mem_delta rfl).congr fun t ht => ?_
  exact congrArg (_ * ·) (H.match_theme hp (h.tk ht) (G _ ht))

variable [ElemTheory]

theorem charge : Arc (fun t => faceValue b p.phase (u t)) := by
  simp only [faceValue, fee_bar]
  refine ((Arc.const _).mul ((Arc.const _).mul ((H.pen_arc h).apply 0))).phase ?_
  intro t ht
  rw [← mul_sub, ← mul_sub]
  exact (hp.wage.mul (H.step hp h ht).ax.price).mono (by rw [neg_add_cancel])

theorem stride : Stride o p u where
  here := h.tk
  path := h.zoom
  arc := h.probe.arc
  width := H.pane_width (valid hp) h.probe ((H.pin hp).shutter (h.tk zero_mem_delta))
  walk := H.walk hp h
  bar := by
    have a := H.repay hp h (fun _ r => .zero (H.active hp r))
      (by rw [map_zero, zero_mul]; exact Price.zero)
    simp only [theme_zero, KC.phase_zero, mul_one, map_zero] at a
    exact a.mul (H.charge hp h)
  ray t := by
    have a := H.repay hp h (fun _ r => H.ray_entry hp r t) t.bill
    refine (a.mul (H.charge hp h)).congr fun i _ => ?_
    dsimp only
    rw [theme _ _ t.visible, mul_right_comm, mul_assoc, exposed,
      faceValue, faceValue, Pod.phaseTT, KC.phase_add]
    rfl

end Rig

namespace Rig
variable (H : Rig o)
include H

theorem track {e : Age} (he : e.Valid b) {d t c j q₀} (h : zoom o e d)
    (ht : t ∈ delta) (a : (screen o e).Active (d t) c j) (q : o.toJar.Point c (d t) q₀) :
    ∃ k, o.toJar.Track (screen o e).widths (screen o e).x c d k ∧ k t = q₀ :=
  H.geo.weather.pose (H.hours he).moderate h ht q
    (a.slot.pulse.high (H.hours he).pulse)

theorem active_zone {e : Age} (he : e.Valid b) {d c j k}
    (a : (screen o e).Active d c j) (s : b.Shutter k) (w : k ∈ o.a.window c)
    (x : b.ann.pocketChart k = d.2.2) : k ∈ (day o e).zone := by
  have h := (H.hours he).admits.sturdy.tiny (Arc.const d)
    (fun _ _ => mem_disc.mpr (by rw [sub_self]; exact .zero)) a.lit
  obtain ⟨q, r, e⟩ := H.track he h zero_mem_delta a (H.point w s x)
  have z := r.probe.zone
  rwa [Function.comp_apply, e, H.right w] at z

variable (hp : p.Right)
include hp

theorem also {d d'} (l : (screen o p.age).Also d d') : p.Reaches d ↔ p.Reaches d' := by
  rw [H.located hp, H.located hp, Located, Located, ← l.active]
  exact and_congr_right fun a => l.node a (H.hours (valid hp)).pad_le

theorem forward [ElemTheory] {d t} (h : zoom o p.age d) (ht : t ∈ delta)
    (r : p.Reaches (d t)) :
    ∃ u : K → StubSlip, (∀ i, (u i).1 = d i) ∧ Stride o p u := by
  have a := H.active hp r
  obtain ⟨q₀, tq, _⟩ := H.geo.seating.center a.lit a.slot.window
  obtain ⟨q, g, _⟩ := H.track (valid hp) h ht a tq
  refine ⟨fun i => (d i, o.toJar.beat (d i), (o.a.lensAt p.c).port (q i)),
    fun _ => rfl, H.stride hp ?_⟩
  refine ⟨?_, g.probe, g.beat, fun _ hi => mem_disc.mp (g.width hi)⟩
  intro i hi
  have r' := (H.also hp ((H.hours (valid hp)).admits.sturdy.pose h ht hi a.lit)).mp r
  exact H.transver hp r' (H.port (g.point hi).stalls.1) (g.point hi).screen

/-! ## Booth probes as ticket strides -/

omit H hp [Request] [Design] [Forecast] [E.Size] [FrameTheory] in
theorem stable {f : K → K} {r s x t} (h : ∀ i ∈ delta, High s (f i - f 0))
    (e : r ≤ s) (ht : t ∈ delta) (hw : Price r (f t - x)) {i} (hi : i ∈ delta) :
    Price r (f i - x) := by
  simpa only [sub_sub_sub_cancel_right, sub_add_sub_cancel] using
    (((h i hi).sub (h t ht)).price.mono e).add hw

variable {z} (w : (b.checks p.width).walk z)
include w

theorem wax_to {t} (ht : t ∈ delta) (hw : p.Wax (z t)) {i} (hi : i ∈ delta) :
    p.Wax (z i) := by
  have q := H.hours (valid hp)
  exact fun j => stable ((w.1 j).2) (by
    fin_cases j
    · exact add_le_add q.pulse_le le_rfl
    · exact q.pad_le
    · exact q.pad_le) ht (hw j) hi

omit H hp [FrameTheory] in
theorem test_step (t) (ht : t ∈ delta) :
    Step o p (fun i => o.a.qs (z i) 0) (fun i => (z i).2 0) t where
  pulse := by rw [Atlas.vert_qs, Atlas.vert_qs]; exact (w.1 0).2 t ht
  x := (w.1 1).2 t ht
  y := (w.1 2).2 t ht
  time := (w.2 0).2 t ht
  ax := by change High _ (_ * (0 - 0)); rw [sub_self, mul_zero]; exact .zero

variable (hw : ∀ i ∈ delta, p.Wax (z i))
include hw

theorem test_move {t} (ht : t ∈ delta) :
    High (b.dayX p.width) (key p (z t) - key p (z 0)) ∧
    door p (z t) ∈ box ((day o p.age).width (door p (z 0))) (door p (z 0)) := by
  have h := H.hours (valid hp)
  have l i hi := H.r.meter.write p.c p.n.job ((z i).2 0) (H.patch hp (hw i hi))
  have g := H.r.meter.gauge (l _ ht) (l _ zero_mem_delta) h.x
  have gt := H.r.meter.gauge (l _ ht) (l _ zero_mem_delta) h.t
  have s := test_step w t ht
  have xy := g.spatial.mpr ⟨s.x, s.y⟩
  have f := gt.fibers (s.pulse.price.mono (H.pulse_wide hp))
  have sh : b.Shutter (door p (z 0)) :=
    (H.pin hp).shutter (H.test hp (hw _ zero_mem_delta)).1
  rw [width _ sh]
  refine ⟨g.pulse.mpr ?_, mem_box.mpr fun i => ?_⟩
  · rw [add_comm]; exact s.pulse
  · fin_cases i
    · exact f.1.mpr s.time
    · exact f.2.mpr s.ax
    · exact xy.1
    · exact xy.2

theorem test_trail : Trail o p (fun t => p.test (z t)) := by
  have e t ht := (H.test hp (hw t ht)).1
  have q : Arc (fun t => o.a.qs (z t) 0) := by
    intro i
    fin_cases i
    · exact .const _
    · exact (w.1 0).1.add (.const _)
    · exact (w.1 1).1
    · exact (w.1 2).1
  have ξ := (H.r.meter.hol_mark p.c p.n.job).arc q fun _ ht => H.patch hp (hw _ ht)
  have k := (H.r.meter.hol_send p.c).arc ((w.2 0).1.pair q)
    fun _ ht => ⟨trivial, H.patch hp (hw _ ht)⟩
  refine ⟨e, ?_, ξ, fun _ ht => (H.test_move hp w hw ht).1⟩
  have a := e 0 zero_mem_delta
  refine ⟨?_, k, H.active_zone (valid hp) (H.active hp ⟨_, _, a⟩)
    ((H.pin hp).shutter a) a.win a.pos, fun _ ht => (H.test_move hp w hw ht).2⟩
  refine ⟨?_, ?_, ?_, fun ht => (w.2 1).2 _ ht⟩
  · change Arc (fun t => start (z t))
    intro i
    fin_cases i
    · exact .const _
    · exact .const _
    · exact (w.2 1).1
  · intro t _
    change High _ ((0-0)/_/_)
    rw [sub_self, zero_div, zero_div]; exact .zero
  · intro t _ _
    change High _ ((0-0)*3/_)
    rw [sub_self, zero_mul, zero_div]; exact .zero

omit hw in
theorem back_stride [ElemTheory] {t} (ht : t ∈ delta) (hx : p.Wax (z t)) :
    ∃ u, Set.EqOn (fun i => p.table (u i)) z delta ∧ Stride o p u :=
  have hw (i) (hi : i ∈ delta) := H.wax_to hp w ht hx hi
  ⟨_, fun _ hi => (H.test hp (hw _ hi)).2, H.stride hp (H.test_trail hp w hw)⟩

end Rig

end

/-!
# Ticket moves and clasp terminal

Here we prove compatibility of phase, frame and slot packets across
all changes of representative -- between two tickets on the same
booth (or tied booths), between two tickets for the same seat,
and across seat translations (integer, beat, rest and axial).

We also verify the geometry of axial tones, and give a sufficient
criterion (Insurance) for the clasp conclusions.

Our common parametrization (Shift) distinguishes

* a flight `s` between pre-pockets,
* a flight `B` between post-pockets.

The post-flight has time and slow-variable components making
a round trip; its axial component measures, up to axial periods,
a distinguished north displacement `t` in the seat translation.
-/

section

open ZoomCalc Place Aurora Rotate T.Glide
open scoped ArrayFast ZoomCalc.Tablet

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Zoom] [FrameTheory]
variable {b : Book} {o : Office b}
variable {p : Pod o.toJar} {d d' : PixelSite} {s B : Air} {t : K}

/-- Time and axial components in pocket units. -/
abbrev τ (b : Book) (B : Air) := B 0 / b.ann.red / b.ann.pocketUnit
abbrev ζ (b : Book) (B : Air) := B 1 * 3 / b.ann.pocketUnit

structure Shift (b : Book) (d d' : PixelSite) (s B : Air) (t : K) : Prop where
  zero : s 2 = 0
  diff : d'.1 + s = B + d.1
  pos : (Sky.turn s).pos d.2.2 = d'.2.2
  int : IntK (d'.2.1 - d.2.1)
  round : Round b.yr.time.inherited b.yr.time.slow (B 2) (B 0)
  spin : Turn (b.mz * (B 1 - t))

section
omit [FrameTheory] [E.Size]

theorem Shift.symm (h : Shift b d d' s B t) : Shift b d' d (-s) (-B) (-t) where
  zero := by simp [h.zero]
  diff := by
    rw [show d'.1 = B + d.1 - s from eq_sub_of_add_eq h.diff]
    abel
  pos := by rw [← h.pos, ← Iso.pos_trans, ← Sky.turn_add, add_neg_cancel, Sky.turn_zero,
    Iso.pos_ident]
  int := by rw [← neg_sub]; exact h.int.neg
  round := h.round.neg
  spin := by
    rw [Turn, Pi.neg_apply, show -B 1 - -t = -(B 1 - t) by ring, mul_neg, neg_div]
    exact IntK.neg h.spin

theorem fly_fly (b : Book) (a v k) :
    b.fly a (b.fly v k) = b.fly (a+v) k := by
  unfold Book.fly
  rw [slide_slide, add_comm a]
  simp only [Pi.add_apply, add_mul, add_div]

theorem fly_zero (b : Book) (k) : b.fly 0 k = k := by simp [Book.fly, slide_zero]

theorem fly_inj (b : Book) (a) : Function.Injective (b.fly a) := by
  intro x y h
  replace h := congrArg (b.fly (-a)) h
  simpa only [fly_fly, neg_add_cancel, fly_zero] using h

end

section
omit [Request] [Design] [Forecast] [E.Size] [FrameTheory]

theorem phase_eq {x y : K} (h : Turn (x-y)) : KC.phase x = KC.phase y := by
  have j := IntK.wave_eq_one h
  rw [KC.wave, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_ne_zero), KC.phase_sub] at j
  exact (div_eq_one_iff_eq (KC.phase_ne_zero _)).mp j

theorem comp_period {x y z : K} (hy : y ≠ 0) (h : IntK (x/y)) (t : Turn (y*z)) :
    Turn (x*z) := by
  rw [Turn]
  convert h.mul t using 1
  field_simp [hy]

theorem turn_zero : Turn 0 := by rw [Turn, zero_div]; exact .zero

end

namespace Rig

variable (H : Rig o)
include H

theorem unit_ne : b.ann.pocketUnit ≠ 0 := H.r.ready.regular.pocketUnit_pos.ne'
theorem red_ne : b.ann.red ≠ 0 := H.r.ready.regular.red_pos.ne'
theorem time_ne : b.timeUnit ≠ 0 :=
  mul_ne_zero (mul_ne_zero H.r.ready.time_pos.ne' H.unit_ne) H.red_ne
theorem ax_ne (c) : o.a.ax c ≠ 0 := (H.r.tariff.ax c).low.ne_zero

theorem τ_eq (B) : τ b B * b.ann.pocketUnit * b.ann.red = B 0 :=
  by rw [τ, div_mul_cancel₀ _ H.unit_ne, div_mul_cancel₀ _ H.red_ne]
theorem ζ_eq (B) : ζ b B * b.ann.pocketUnit / 3 = B 1 :=
  by rw [ζ, div_mul_cancel₀ _ H.unit_ne, mul_div_cancel_right₀ _ (by norm_num)]

theorem fly_chart {c k} (w : k ∈ o.a.window c) (s) :
    b.ann.pocketChart (b.fly s k) = (Sky.turn s).pos (b.ann.pocketChart k) := by
  rw [H.geo.aperture.fly (H.geo.atlas.here w), Sky.turn, Iso.pos_az_eq]
  rfl

theorem fly_jac {c k} (w : k ∈ o.a.window c) (s) :
    o.a.paneJac c (b.fly s k) = (Sky.turn s).m * o.a.paneJac c k := by
  change o.a.paneJac c (slide (τ b s) (ζ b s) k) = Iso.azMat _ * _
  rw [(H.pane.here w).slide_eq, H.ζ_eq, Iso.azMat_eq_rotM]

theorem round_turn (hb : Round b.yr.time.inherited b.yr.time.slow (B 2) (B 0)) :
    Turn (b.timeUnit * τ b B) := by
  rw [Book.timeUnit, show _ * τ b B = b.yr.time.inherited * (τ b B * b.ann.pocketUnit *
    b.ann.red) by ring, H.τ_eq]
  exact hb.fast

theorem round_chi (hb : Round b.yr.time.inherited b.yr.time.slow (B 2) (B 0)) (k) :
    IntK (o.a.lamp.χ (b.fly B k) - o.a.lamp.χ k) := by
  change IntK (o.a.lamp.χ (slide (τ b B) _ _) - _)
  rw [Lamp.χ, H.r.clear.slide_eq, Lamp.χ, mul_add, add_sub_cancel_left]
  have H' := comp_period H.time_ne H.r.time (H.round_turn hb)
  rw [Turn, mul_assoc, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero K.pi_ne_zero)] at H'
  exact H'

theorem beat_shift (h : Shift b d d' s B t) (hd : b.Lit d.2.2) :
    o.beat d' = o.beat d := by
  obtain ⟨k, sh, x⟩ := hd
  have x' : b.ann.pocketChart (b.fly s k) = d'.2.2 := by
    rw [H.geo.aperture.fly (H.geo.aperture.shutter sh), x, flight]
    exact Eq.trans (Iso.pos_az_eq ..).symm h.pos
  rw [H.beat (k := b.fly s k) (shutter_eq (slide_two ..) (slide_three ..) sh) x', H.beat sh x]
  apply dial_eq
  rw [bell, bell, fly_fly, h.diff, ← fly_fly, add_sub_add_comm]
  exact h.int.add (H.round_chi h.round _)

/-- Theme phase transportation in the post pocket. -/
theorem theme_shift (h : Shift b d d' s B t)
    {c j y} (hy : o.a.Ticket c j y) (hi : ∀ r i, IntK (y r i)) (ξ)
    {k} (w : k ∈ o.a.window c) :
    KC.phase (o.a.theme c y ξ (b.fly B k)) =
      KC.phase (o.a.toll c y * t) * KC.phase (o.a.theme c y ξ k) := by
  rw [← KC.phase_add]
  apply phase_eq
  have hz : ζ b B * Atlas.unit b = B 1 := by rw [Atlas.unit, ← mul_div_assoc, H.ζ_eq]
  change Turn (o.a.theme _ _ _ (slide (τ b B) (ζ b B) k) - _)
  rw [hy.slide ξ w (τ b B) (ζ b B), hz, Turn]
  convert IntK.add (comp_period H.time_ne (hy.time hi) (H.round_turn h.round))
    (comp_period H.r.ready.mz_pos.ne' (hy.toll hi) h.spin) using 1
  ring

end Rig

section
omit [FrameTheory]

omit [E.Size] in
theorem Shift.path (h : Shift b d d' s B t) (a : Air) :
    Dance b a (a - s) (Sky.turn s) :=
  .rest (by rw [sub_sub_cancel]; exact h.zero) (by rw [sub_sub_cancel])

theorem Shift.seats [Socket] (h : Shift b d d' s B t) {e f} (hf : Cabin o e f)
    (l χ) (ht : ∀ d z, f.seats (north d z) l = KC.phase (χ*z) • f.seats d l) :
    f.seats d' l = KC.phase (χ*t) • (Sky.turn s).mat (f.seats d l) := by
  let a := d.1 + Pi.single 1 t - s
  have rest : f.seats (a, d.2.1, d'.2.2) l =
      KC.phase (χ*t) • (Sky.turn s).mat (f.seats d l) := by
    rw [← h.pos]
    change f.seats (partner a (Sky.turn s) (north d t)) _ = _
    rw [hf.dance (d := north d t) (v := a) (h.path _), ht]
    exact map_smul (act _) _ _
  have beat : Beat .entered b.yr.time b.mz (d'.1 - a) := by
    rw [show d'.1 - a = B - Pi.single 1 t from by
      unfold a; rw [sub_sub_eq_add_sub, h.diff]; abel]
    constructor
    · rw [Pi.sub_apply, Pi.single_eq_same]; exact h.spin
    · rw [Cadence.RoundAt]
      simpa using h.round
  have eq' := hf.dance (d := (d'.1, d.2.1, d'.2.2)) (.beat beat rfl) l
  simp only [partner, Iso.pos_ident, Iso.mat_ident] at eq'
  rw [← rest, eq']
  have q := periodic_seat hf.regular.loop d'.1 d'.2.2 l d.2.1 _ (cartInt_k.mpr h.int)
  rw [add_sub_cancel] at q
  exact q

omit [E.Size] in
theorem Shift.post (h : Shift b d d' s B t) (k) :
    b.fly d'.1 (b.fly s k) = slide (τ b B) (ζ b B) (b.fly d.1 k) := by
  rw [fly_fly, h.diff, ← fly_fly]
  rfl

end

abbrev time (o : Office b) (p : Pod o.toJar) (u : StubSlip) :=
  o.a.time p.c p.n.job u.2.1 (postSky b u)

abbrev head (o : Office b) (q : KV 4) := ![o.a.vert q, q 2, q 3]

omit [FrameTheory] in
theorem tied {u v} : p.tied u v ↔
    head o (unspool o p u) = head o (unspool o p v) ∧
    b.DeckT (u.1.1 2 - v.1.1 2) (time o p u - time o p v) := Iff.rfl

namespace Rig

variable (H : Rig o) (hp : p.Right)

include H

theorem head_tram (c z q) : head o (o.a.tram c z q) = head o q := by
  unfold head; rw [H.r.meter.vert]
  simp only [Atlas.tram, slide_two, slide_three]

include hp

theorem crosses (h : Shift b d d' s B t)
    {ξ k} (r : p.Reach d ξ k) : p.Reach d' ξ (b.fly s k) where
  beat := (H.beat_shift h ⟨_, H.shutter hp r.win r.wax, r.pos⟩).trans r.beat
  pos := by rw [H.fly_chart r.win, r.pos, h.pos]
  win := fly_win r.win _
  wax := by
    rw [H.wax hp (fly_win r.win _), h.post, H.r.meter.unroll _ _ (fly_win r.win _),
      Atlas.tram, slide_node]
    exact (H.wax hp r.win _ _).mp r.wax

theorem link [Socket] (h : Shift b d d' s B t) {ξ k} (r : p.Reach d ξ k) :
    Link o p (d, ξ, k) (d', ξ, b.fly s k) (Sky.turn s) t where
  left := r
  right := H.crosses hp h r
  tie := by
    rw [tied]
    simp only [unspool, time, postSky, h.post,
      H.r.meter.unroll _ _ (fly_win r.win d.1), H.head_tram, true_and, H.r.meter.time]
    have eq : d'.1 2 = B 2 + d.1 2 := by
      simpa only [Pi.add_apply, h.zero, add_zero] using congrFun h.diff 2
    rw [sub_add_cancel_left, eq, sub_add_cancel_right, Book.DeckT, neg_mul, neg_mul, H.τ_eq]
    exact h.round.neg
  bar := by
    unfold Adjusts faceValue
    rw [h.post, ← KC.phase_add, fee_bar, fee_bar, H.r.meter.unroll _ _ (fly_win r.win _)]
    have c (q) : o.a.ax p.c * o.a.tram p.c (ζ b B) q 0 =
        o.a.ax p.c * q 0 + ζ b B := by
      rw [Atlas.tram, slide]
      change _ * (q 0 + ζ b B / o.a.ax p.c) = _
      rw [mul_add, mul_div_cancel₀ _ (H.ax_ne _)]
    rw [c, mul_add (p.ζ * _), show p.ζ*b.cashUnit * ζ b B = p.ζ*b.mz * B 1 by
      rw [Book.cashUnit, show p.ζ * _ * ζ b B =
        p.ζ*b.mz * (ζ b B * b.ann.pocketUnit / 3) by ring, H.ζ_eq]]
    apply phase_eq; rw [Turn]
    convert hp.int.mul h.spin using 1
    ring
  ray {_ _} title := by
    have g := (H.ray_entry hp ⟨_, _, r⟩ title).witness
    have hy := (H.r.receipt hp.works).ticket (fun r n => (g.hit n).job)
    have eq := H.theme_shift h hy (fun r i => (g.budget r i).int) ξ (fly_win r.win d.1)
    rw [theme _ _ title.visible, theme _ _ title.visible, toll _ _ title.visible] at eq
    unfold Adjusts faceValue
    rw [h.post]
    exact eq
  path := ⟨h.pos, _, h.path _⟩
  jac := H.fly_jac r.win s
  seats := h.seats

theorem crossing [Socket] (h : Shift b d d' s B t) :
    Crossing o p d d' (Sky.turn s) t where
  iff_reaches :=
    ⟨fun ⟨_, _, r⟩ => ⟨_, _, H.crosses hp h r⟩, fun ⟨_, _, r⟩ => ⟨_, _, H.crosses hp h.symm r⟩⟩
  link := fun ⟨_, _, r⟩ => ⟨_, _, rfl, rfl, H.link hp h r⟩

end Rig

section
omit [FrameTheory] [E.Size]

theorem wind (b : Book) (d t) :
    Shift b d (north d t) 0 (Pi.single 1 t) t where
  zero := rfl
  diff := by simp [north, add_comm]
  pos := by rw [Sky.turn_zero, Iso.pos_ident]; rfl
  int := by simp [north]
  round := by simpa using (Round.zero (f := b.yr.time.inherited) (μ := b.yr.time.slow))
  spin := by simpa using turn_zero

theorem loop (b : Book) (a θ X) {z} (hz : CartInt z) :
    Shift b (a, θ, X) (a, θ+z, X) 0 0 0 where
  zero := rfl
  diff := by simp
  pos := by rw [Sky.turn_zero, Iso.pos_ident]
  int := by simpa using cartInt_k.mp hz
  round := Round.zero
  spin := by simpa using turn_zero

theorem move {a φ} (h : Dance b d.1 a φ) :
    ∃ s B, Sky.turn s = φ ∧ Shift b d (partner a φ d) s B 0 := by
  rcases h with ⟨beat, rfl⟩ | ⟨zero, rfl⟩
  · refine ⟨0, -(d.1 - a), Sky.turn_zero, ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [partner]
    · rw [Sky.turn_zero]; rfl
    · simp [partner]
    · exact Round.neg beat.round
    · rw [Turn, sub_zero, Pi.neg_apply, mul_neg, neg_div]
      exact beat.spin.neg
  · refine ⟨d.1-a, 0, rfl, ⟨zero, ?_, rfl, ?_, Round.zero, ?_⟩⟩
    · simp [partner]
    · simp [partner]
    · simpa using turn_zero

omit [Request] [Design] [Forecast]

theorem turn_period {z} (h : Turn z) : Sky.turn ![0, z, 0] = Iso.ident := by
  change Iso.az 0 z = _
  have e : KC.phase z = KC.phase 0 := phase_eq (by rwa [sub_zero])
  have c : K.cos z = K.cos 0 := by simpa only [KC.phase_re] using congrArg KC.re e
  have s : K.sin z = K.sin 0 := by simpa only [KC.phase_im] using congrArg KC.im e
  rw [← Iso.az_zero]
  refine Iso.ext ?_ rfl
  change Iso.azMat z = Iso.azMat 0
  ext i j; simp only [Iso.azMat, Matrix.of_apply]
  split <;> simp only [c, s]

theorem dial_diff {x y} (h : dial x = dial y) : IntK (x-y) := by
  rw [dial, dial] at h
  rw [show x-y = x.floor-y.floor by linear_combination h]
  exact IntK.sub (.floor _) (.floor _)

end

abbrev air (b : Book) (t z v : K) : Air :=
  ![t*b.ann.pocketUnit*b.ann.red, b.ann.pocketUnit*z/3, v]

namespace Rig

variable (H : Rig o)
include H

theorem fly_air (t z v k) : b.fly (air b t z v) k = slide t z k := by
  change slide (t*_ * b.ann.red/b.ann.red/_) (b.ann.pocketUnit*z/3*3/_) k = _
  rw [mul_div_cancel_right₀ _ H.red_ne, mul_div_cancel_right₀ _ H.unit_ne,
    div_mul_cancel₀ _ (by norm_num), mul_div_cancel_left₀ _ H.unit_ne]

omit H [FrameTheory] in
theorem head_unique {q q'} (eq : head o q = head o q') (hz : q 0 = q' 0) :
    q = q' := by
  funext i; fin_cases i
  · exact hz
  · have f : q 1 - o.a.lamp.τ^3 * q 0 = q' 1 - o.a.lamp.τ^3 * q' 0 := congrFun eq 0
    rw [hz] at f
    exact sub_left_inj.mp f
  · exact congrFun eq 1
  · exact congrFun eq 2

theorem head_eq (c) {q q'} (eq : head o q = head o q') :
    ∃ z, o.a.tram c z q = q' := by
  refine ⟨(q' 0 - q 0)*o.a.ax c, head_unique ((H.head_tram ..).trans eq) ?_⟩
  rw [Atlas.tram, mul_div_cancel_right₀ _ (H.ax_ne _)]
  exact add_sub_cancel ..

variable {u v : StubSlip}

theorem mark (r : p.Ticket u) : o.a.mark p.c p.n.job (unspool o p u) = u.2.1 :=
  (H.r.meter.read _ _ (fly_win r.win _)).mark

theorem send (r : p.Ticket u) :
    o.a.send p.c (time o p u) (unspool o p u) = postSky b u :=
  (H.r.meter.read _ _ (fly_win r.win _)).send

theorem translate (r : p.Ticket u) (r' : p.Ticket v) (ht : p.tied u v) :
    u.2.1 = v.2.1 ∧ ∃ B : Air, B 2 = v.1.1 2 - u.1.1 2 ∧
      b.fly B (postSky b u) = postSky b v ∧
      Round b.yr.time.inherited b.yr.time.slow (B 2) (B 0) := by
  obtain ⟨e, f⟩ := tied.mp ht
  obtain ⟨z, hz⟩ := H.head_eq p.c e
  constructor
  · rw [← H.mark r, ← H.mark r', ← hz, H.r.meter.mark]
  refine ⟨air b (time o p v - time o p u) z _, rfl, ?_, ?_⟩
  · rw [H.fly_air, ← H.send r, ← H.r.meter.send, hz, add_sub_cancel, H.send r']
  · have g := Round.neg f
    rw [neg_sub, ← neg_mul, ← neg_mul, neg_sub] at g
    exact g

variable (hp : p.Right)
include hp

theorem tick (r : p.Ticket u) :
    dial (u.1.2.1 + o.a.lamp.χ (postSky b u)) = u.2.1 :=
  (H.beat (H.shutter hp r.win r.wax) r.pos).symm.trans r.beat

variable [Socket]

theorem span (r : p.Ticket u) (r' : p.Ticket v) (ht : p.tied u v) :
    ∃ φ t, Link o p u v φ t := by
  obtain ⟨eq, B, hB, hf, hr⟩ := H.translate r r' ht
  let s := B + u.1.1 - v.1.1
  have diff : v.1.1 + s = B + u.1.1 := add_sub_cancel ..
  have pre : b.fly s u.2.2 = v.2.2 := by
    apply fly_inj b v.1.1
    rw [fly_fly, diff, ← fly_fly]
    exact hf
  have i := dial_diff ((H.tick hp r').trans (eq.symm.trans (H.tick hp r).symm))
  rw [add_sub_add_comm, ← hf] at i
  have h : Shift b u.1 v.1 s B (B 1) :=
    { zero := by simp only [s, Pi.sub_apply, Pi.add_apply, hB, sub_add_cancel, sub_self]
      diff := diff
      pos := by rw [← r.pos, ← H.fly_chart r.win, pre, r'.pos]
      int := by
        simpa only [add_sub_cancel_right] using (i.sub (H.round_chi hr (postSky b u)))
      round := hr
      spin := by simpa using turn_zero }
  refine ⟨Sky.turn s, B 1, ?_⟩
  have l := H.link hp h r
  rwa [pre, show (v.1, u.2.1, v.2.2) = v by rw [eq]] at l

theorem deck (r : p.Ticket u) (r' : p.Ticket v) (eq : u.1 = v.1) :
    Link o p u v .ident 0 := by
  obtain ⟨z, tz, c, hz⟩ := H.geo.atlas.deck r.win r'.win (by rw [r.pos, r'.pos, eq])
  let s := air b 0 z 0
  have ht : Sky.turn s = Iso.ident := by
    simp only [s, air, zero_mul]; exact turn_period tz
  have h : Shift b u.1 v.1 s s 0 :=
    { zero := rfl
      diff := by rw [eq, add_comm]
      pos := by rw [ht, Iso.pos_ident, eq]
      int := by rw [eq, sub_self]; exact .zero
      round := by
        change Round _ _ 0 (0 * _ * _)
        rw [zero_mul, zero_mul]; exact .zero
      spin := by
        change Turn (_ * (b.ann.pocketUnit*z/3 - _))
        convert c using 1
        unfold Book.cashUnit; ring }
  have l := H.link hp h r
  have e : (v.1, u.2.1, b.fly s u.2.2) = v := by
    rw [← r.beat, eq, r'.beat, H.fly_air, ← hz]
  rw [ht, e] at l
  exact l

theorem counter [ElemTheory] : Counter o p where
  toPin := H.pin hp
  unit hs := (H.hours (valid hp)).admits.payable.unit hs.adm
  deck := H.deck hp
  loop a θ X _ hz := Sky.turn_zero ▸ H.crossing hp (loop b a θ X hz)
  move {d _ _} hd := by
    obtain ⟨_, _, rfl, h⟩ := move (d := d) hd
    exact H.crossing hp h
  wind d t := Sky.turn_zero ▸ H.crossing hp (wind b d t)
  span := H.span hp
  forward := H.forward hp
  back w ht := H.back_stride hp w ht

end Rig

/-! ## Auxiliary awning assertions -/

namespace Rig

variable [Socket] (H : Rig o) (hp : p.Right)
include H hp

theorem north_link {ξ k} (r : p.Reach d ξ k) (t) :
    Link o p (d, ξ, k) (north d t, ξ, k) .ident t := by
  simpa only [fly_zero, Sky.turn_zero] using H.link hp (wind b d t) r

theorem north_reach {ξ k} (r : p.Reach d ξ k) (t) :
    p.Reach (north d t) ξ k ∧ p.atBooth (north d t).1 ξ k = p.atBooth d.1 ξ k := by
  have h := wind b d t
  have l := H.north_link hp r t
  refine ⟨l.right, Prod.ext (tied.mp l.tie).1.symm ?_⟩
  have e := h.post k
  rw [fly_zero] at e
  simp only [Pod.atBooth, Atlas.booth, e, H.r.meter.time]
  simp [τ, north]

theorem north_note {r x} (title : p.Title r x) {ξ k} (g : p.Reach d ξ k) :
    coin o d.2.2 (p.stem r x).code = o.a.coin p.c r x ∧
    KC.phase (o.a.note p.c r x ξ (b.fly d.1 k)) =
      KC.phase (o.a.note p.c r x ξ (o.here p.c d)) ∧
    ∀ t, KC.phase (o.a.note p.c r x ξ (b.fly (north d t).1 k)) =
      KC.phase (o.a.coin p.c r x * t) * KC.phase (o.a.note p.c r x ξ (b.fly d.1 k)) := by
  have reach : p.Reaches d := ⟨_, _, g⟩
  refine ⟨H.coin_ray hp title reach, ?_, fun t => (H.north_link hp g t).ray title⟩
  have e := H.match_theme hp (v := (d, ξ, k)) g (H.ray_entry hp reach title)
  simp only [g.beat, theme _ _ title.visible] at e
  exact e.symm

omit H hp [FrameTheory] in
theorem stepAt {u v φ} (l : Link o p u v φ t) :
    StepAt o p u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2 t where
  bar := l.bar
  ray := l.ray
  measure hf k χ ht g := by
    rw [l.seats hf k χ ht, (linear_toGlass ..).map_smul, (g.rotation φ l.jac _).1]

theorem measured {ξ k ξ' k'} (r : p.Reach d ξ k) (r' : p.Reach d' ξ' k')
    (he : p.atBooth d.1 ξ k = p.atBooth d'.1 ξ' k') :
    ∃ t, StepAt o p d ξ k d' ξ' k' t := by
  have h : p.tied (d, ξ, k) (d', ξ', k') := by
    change (b.checks p.width).tie (p.atBooth _ _ _) (p.atBooth _ _ _)
    rw [he]
    exact (b.checks _).self _
  obtain ⟨_, _, l⟩ := H.span hp r r' h
  exact ⟨_, stepAt l⟩

end Rig

/-! ## Dial

We go from booths to the entire late Cabin, verifying the geometry
of the axial tone projector.

At a kept seat with a ray channel, a single speaker always suffices
to generate the label: there is no freedom of a G-only addition
inside the Vault. The speaker gives a coin and a cash offset.
Both work along a pose; the *difference* of their frequencies
gives the dye's exact axial charge.

In the tone argument this makes the cash-shifted index the actual
Fourier index of the paid signal. (See Berth for that argument.)
So here we also verify the resolution of the day test along this
axis and that a large enough discrete vault is being used.
-/

open scoped ComplexConjugate

namespace Rig

variable (H : Rig o) {e : Age} (he : e.Valid b) (late : e.stage = .late)
variable {l : Label b.page} {k : Stem o.a}
include H he

theorem tiny (h : b.Lit d.2.2) : zoom o e (fun _ => d) :=
  (H.hours he).admits.sturdy.tiny (.const _) (fun _ _ => mem_disc_self) h

theorem zero_dye (h : b.Lit d.2.2) : (screen o e).dye d 0 = 1 :=
  (H.hours he).admits.payable.canvas.dye_zero (s := (screen o e).motion (fun _ => d))
    (.inl ⟨_, ⟨_, rfl, H.tiny he h⟩, rfl⟩) 0 zero_mem_delta

theorem dye_ne (h : (screen o e).Admits d l) : (screen o e).dye d l ≠ 0 :=
  right_ne_zero_of_mul_eq_one ((H.hours he).admits.payable.unit h)

theorem neg_spot (h : Spot o e d l) : Spot o e d (-l) :=
  ⟨h.int.neg, (H.hours he).admits.affordable.neg h.adm, h.vault⟩

theorem neg_dye (h : Spot o e d l) :
    (screen o e).dye d (-l) = conj ((screen o e).dye d l) := by
  have g : (screen o e).dye d (-l+l) =
      (screen o e).dye d (-l) * (screen o e).dye d l :=
    (H.hours he).admits.payable.canvas.dye (s := (screen o e).motion (fun _ => d))
      (.inl ⟨_, ⟨_, rfl, H.tiny he h.vault.1⟩, rfl⟩) 0 zero_mem_delta h.int.neg h.int
      (H.neg_spot he h).adm h.adm
  apply mul_right_cancel₀ (H.dye_ne he h.adm)
  rw [← g, neg_add_cancel, H.zero_dye he h.vault.1, (H.hours he).admits.payable.unit h.adm]

theorem channel_stem (h : (screen o e).Speaks d k) :
    channel k.code = .ray k.r := by
  have r := (H.hours he).admits.grammar.read h
  rw [channel, ite_eq_right r.ne, ite_eq_left r.single, r.point]

theorem coin_stem (h : (screen o e).Speaks d k) :
    coin o d.2.2 k.code = o.a.coin k.c k.r k.x ∧ IntK (coin o d.2.2 k.code / b.mz) := by
  have a := H.coinage.speaks (H.sound he) h
  rw [coin, H.channel_stem he h]
  exact ⟨a.1, a.2.1⟩

theorem fee_stem (h : (screen o e).Speaks d k) (t) :
    (screen o e).dye (north d t) k.word =
      (screen o e).dye d k.word * KC.phase ((k.bill*b.mz - coin o d.2.2 k.code)*t) := by
  have g := ((H.hours he).admits.payable.curtain h.entry).shift t
  simp only [Stem.page, toll _ _ h.visible] at g
  rw [(H.coin_stem he h).1]
  exact g

omit H he [FrameTheory] in
theorem vault_iff (late : e.stage = .late) (X) :
    Vault o X ↔ b.Lit X ∧ ¬ (screen o e).Open X := by
  rw [Show.Open, show (screen o e).program.stage = .late from late, or_iff_right (not_not.mpr rfl)]
  rfl

section
include late

omit H he [FrameTheory] in
theorem spot_also (h : Spot o e d l) (g : (screen o e).Also d d') : Spot o e d' l := by
  refine ⟨h.int, g.admits.mp h.adm, ?_⟩
  rw [vault_iff late, ← g.lit, ← g.open_slot h.vault.1, ← vault_iff late]
  exact h.vault

theorem glint_stem (h : Glint o e d l) :
    ∃ k : Stem o.a, (screen o e).Speaks d k ∧ l = k.word := by
  obtain ⟨r, hr⟩ := h.2
  have m : l.1 ≠ 0 ∧ l.1.Single := by
    rw [channel] at hr
    split at hr
    · cases hr
    split at hr
    · exact ⟨by assumption, by assumption⟩
    · cases hr
  obtain ⟨c, j, y, w⟩ := h.1.adm.entry m.1
  let k : Stem o.a := (c, l.1.point, l.1.phrase)
  obtain ⟨job, eq, sp⟩ := (H.hours he).admits.grammar.single w m.2
  have code : k.code = l.1 := by
    rw [Stem.code, show k.job = j from job]
    exact eq
  have entry : (screen o e).Entry d k.c k.job l.1 k.page := code ▸ sp.entry
  exact ⟨k, sp, Prod.ext code.symm (h.1.adm.copy ((vault_iff late _).mp h.1.vault).2 entry)⟩

theorem cases_kept (h : Spot o e d l) (hk : Kept l) :
    l = 0 ∨ ∃ k : Stem o.a, (screen o e).Speaks d k ∧ l = k.word := by
  rcases hk with base|ray
  · have z : l.1 = 0 := by
      change channel l.1 = .base at base
      rw [channel] at base
      split at base
      · assumption
      split at base <;> cases base
    exact Or.inl (Prod.ext z (h.adm.zero ((vault_iff late _).mp h.vault).2 z))
  · exact Or.inr (H.glint_stem he late ⟨h, ray⟩)

-- The coin on any channel.

theorem coin_stable (h : Spot o e d l) (g : (screen o e).Also d d') :
    coin o d'.2.2 l.1 = coin o d.2.2 l.1 := by
  by_cases ray : OnRay l
  · obtain ⟨k, s, rfl⟩ := H.glint_stem he late ⟨h, ray⟩
    exact (H.coin_stem he (g.speaks.mp s)).1.trans (H.coin_stem he s).1.symm
  · rw [coin, coin]
    cases eq : channel l.1
    case ray => exact False.elim (ray ⟨_, eq.symm⟩)
    all_goals rfl

end

theorem also_shift (h : b.Lit d.2.2) (g : Shift b d d' s B t) :
    (screen o e).Also d d' :=
  (H.hours he).admits.sturdy.flight
    (show flight s d.2.2 = _ by rw [← g.pos, Sky.turn, Iso.pos_az_eq]; rfl)
    (H.beat_shift g h).symm

theorem zoom_north {d} (g : zoom o e d) {z : K → K} (a : Arc z)
    (m : ∀ i ∈ delta, High (b.dayT e.t) ((z i-z 0)*3/b.ann.pocketUnit)) :
    zoom o e (fun i => north (d i) (z i)) := by
  obtain ⟨v, x, p, f, w, u, h⟩ := g
  refine ⟨fun i => v i + Pi.single 1 (z i), x, p,
    ⟨⟨?_, ?_, ?_, ?_⟩, f.arc, f.zone, f.move⟩, w, u, ?_⟩
  · apply f.fair.arc.add
    apply arc_pi_iff.mpr
    intro j
    by_cases e : j = 1
    · simpa [e] using a
    · simp only [Pi.single_eq_of_ne e]
      exact .const _
  · intro i hi
    simpa using f.fair.time hi
  · intro i hi no
    simp only [Pi.add_apply, Pi.single_eq_same, add_sub_add_comm, add_mul, add_div]
    exact (f.fair.axis hi no).add (m i hi)
  · intro i hi
    simpa using f.fair.pass hi
  · intro i hi
    have y := ((H.hours he).admits.sturdy.shift (d i) (z i)).1
    refine ⟨ congrArg (· + Pi.single 1 (z i)) (h i hi).1, (h i hi).2.1, ?_⟩
    change IntK ((d i).2.1 - (_ - o.yaw (PixelSite.shift (d i) _).1 (d i).2.2))
    rw [y]
    exact (h i hi).2.2

theorem zoom_axial (h : b.Lit d.2.2) :
    zoom o e (fun i => north d (b.ann.pocketUnit / 3 * mon (b.dayT e.t) * i)) := by
  apply H.zoom_north he (H.tiny he h) ((Arc.const _).mul .id)
  intro i hi
  have u := (mem_delta.mp hi).mul_price (Price.mon (b.dayT e.t))
  rw [zero_add] at u
  convert u using 1
  field_simp [H.unit_ne]
  rw [sub_zero]

omit H he [FrameTheory] in
theorem free (X) : coin o X 0 = 0 := by simp [coin, channel]

omit H he [FrameTheory] in
abbrev flipStem (k : Stem o.a) : Stem o.a := (k.c, k.r, -k.x)

omit H he [FrameTheory] in
theorem page_flip (k : Stem o.a) : (flipStem k).page = -k.page :=
  map_neg k.r.put _

omit H he [FrameTheory] in
theorem code_flip (k : Stem o.a) : (flipStem k).code = -k.code := by
  rw [Stem.code, page_flip, map_neg]
  rfl

omit H he [FrameTheory] in
theorem word_flip (k : Stem o.a) : (flipStem k).word = -k.word := by
  rw [Stem.word, code_flip, page_flip, map_neg]
  rfl

omit H he [FrameTheory] in
theorem flip_speaks (h : (screen o e).Speaks d k) :
    (screen o e).Speaks d (flipStem k) where
  active := h.active
  visible i hi := by change -(k.x i) = 0; rw [h.visible i hi, neg_zero]
  ne := neg_ne_zero.mpr h.ne
  budget := h.budget.neg
  hit := h.hit

theorem coin_flip (h : (screen o e).Speaks d k) :
    coin o d.2.2 (-k.code) = -coin o d.2.2 k.code := by
  rw [← code_flip, (H.coin_stem he (flip_speaks h)).1, (H.coin_stem he h).1]
  exact neg_dotProduct _ _

omit he in
theorem axis_loop (a n) (hi : IntK n) :
    Dance b a (a + Pi.single 1 (period b * n)) .ident := by
  rw [period]
  refine .beat ?_ rfl
  rw [sub_add_cancel_left]
  refine ⟨?_, ?_⟩
  · rw [Pi.neg_apply, Pi.single_eq_same]
    convert hi.neg using 1
    field_simp [H.r.ready.mz_pos.ne', K.pi_ne_zero]
  · rw [Cadence.RoundAt]
    simp
    exact .zero

omit he in
theorem i_pos : 0 < b.i 2 := by eprice [H.r.tariff.f]

theorem stored {cash} (c : Price (-(4*b.i 2)) cash) {z} (hi : IntK z)
    (p : Price (-b.dayT e.t) ((z+cash)*b.cashUnit)) : InVault b z := by
  have low : Low (b.i 2) b.cashUnit :=
    H.r.tariff.cash_low.mono (by eprice [H.r.tariff.f])
  have h := Age.price_of_can_pay he H.r.tariff.f low p
  have w := (h.mono (by linarith only [H.i_pos] : -(4*b.i 2) ≤ _)).sub c
  rw [add_sub_cancel_right] at w
  have y := (w.high (by linarith only [H.i_pos] : -8*b.i 2 < _)).abs_lt_mon
  let x : J.Zed := ⟨z, hi⟩
  refine ⟨⟨x, ?_⟩, rfl⟩
  change (|x|).val ≤ K.floor _
  apply (|x|).int.le_floor_iff.mpr
  rw [J.Zed.val_abs]
  exact y.le

variable [Wire]

theorem bill_price (h : (screen o e).Speaks d k) :
    Price (-(4*b.i 2)) k.bill := by
  have bnd := Age.budget_price he H.r.tariff.f h.budget
  rw [← mul_one k.bill]
  change Price _ (Slate.cash (k.r.put k.x) * 1)
  apply Place.cash_put
  intro a _
  rw [mul_one]
  exact bnd.apply _

theorem bill_host (h : (screen o e).Speaks d k)
    (g : channel k.code ∈ Kin.host e.j) :
    Price (-b.dayT e.t) (k.bill * b.cashUnit) := by
  rw [H.channel_stem he h] at g
  rcases g with g | ⟨r, eq, old⟩
  · change Channel.ray _ = .base at g
    cases g
  cases eq
  exact Age.cash_old he H.r.tariff.f h.budget old

theorem stamp (s : Spot o e d k.word) (h : (screen o e).Speaks d k) :
    Receipt o e d k.word k.bill where
  coin := (H.coin_stem he h).2
  dye_ne := H.dye_ne he s.adm
  dye := H.fee_stem he h
  vault := H.stored he (H.bill_price he h)
  host := H.bill_host he h

omit [Wire] in
theorem stamp_zero (s : Spot o e d 0) : Receipt o e d 0 0 where
  coin := by simp [free]
  dye_ne := H.dye_ne he s.adm
  dye t := by
    have v : b.Lit (north d t).2.2 := s.vault.1
    rw [H.zero_dye he s.vault.1, H.zero_dye he v]
    simp [free]
  vault := H.stored he .zero
  host _ := by rw [zero_mul]; exact .zero

include late

omit [Wire] in
theorem vignette_coin (s : Spot o e d l) (hk : Kept l) :
    coin o d.2.2 l.1 = o.vignette.coin d.2.2 l.1 ∧
    ((d.2.2, l.1) ∈ Vignette.faces o.toJar ∨ l.1 = 0) := by
  rcases H.cases_kept he late s hk with rfl | ⟨k, sp, rfl⟩
  · exact ⟨(free _).trans (H.coinage.zero _).symm, Or.inr rfl⟩
  refine ⟨?_, .inl ⟨_, H.sound he, d, k, sp, rfl, rfl⟩⟩
  change coin _ _ k.code = _
  rw [coin, H.channel_stem he sp]
  rfl

theorem fixed (s : Spot o e d l) (hk : Kept l) :
    ∃ cash, Receipt o e d l cash ∧ ∀ ⦃d'⦄, (screen o e).Also d d' → Receipt o e d' l cash := by
  rcases H.cases_kept he late s hk with rfl | ⟨k, sp, rfl⟩
  · exact ⟨_, H.stamp_zero he s, fun _ g => H.stamp_zero he (spot_also late s g)⟩
  · exact ⟨_, H.stamp he s sp, fun _ g =>
      H.stamp he (spot_also late s g) (g.speaks.mp sp)⟩

theorem toDial : Dial o e where
  mz := H.r.ready.mz_pos.ne'
  loop := H.axis_loop
  north_spot s t := ⟨s.int, ((H.hours he).admits.sturdy.shift _ _).2.admits.mp s.adm, s.vault⟩
  receipt s hk := by
    obtain ⟨cash, h, _⟩ := H.fixed he late s hk
    exact ⟨cash, h⟩
  lift_coin :=
    (H.coinage.lift.comp (.pair LiftsOn.id.fst.snd.snd LiftsOn.id.snd.fst)
      (fun _ h => (H.vignette_coin he late h.1 h.2).2)).congr
        (fun _ h => (H.vignette_coin he late h.1 h.2).1.symm)
  coin_neg s hk := by
    rcases H.cases_kept he late s hk with rfl|⟨k, h, rfl⟩
    · simp [free]
    · exact H.coin_flip he h
  coin_dance {d _} s _ _ _ hd := by
    obtain ⟨_, _, _, h⟩ := move (d := d) hd
    exact H.coin_stable he late s (H.also_shift he s.vault.1 h)
  tune {d l} g hk t ht s z := by
    obtain ⟨cash, _, good⟩ := H.fixed he late s hk
    refine ⟨H.zoom_north he g (.const z) (by
      intro i _; rw [sub_self, zero_mul, zero_div]; exact .zero),
      (KC.phase ((cash*b.mz - coin o (d t).2.2 l.1)*z))⁻¹, fun u hu => ?_⟩
    have a := (H.hours he).admits.sturdy.pose g ht hu s.vault.1
    have eq := H.coin_stable he late s a
    refine ⟨eq, ?_⟩
    rw [(good a).dye, eq, mul_comm _ (_*_), mul_assoc,
      mul_inv_cancel₀ (KC.phase_ne_zero _), mul_one]
  axial v := H.zoom_axial he v.1

end Rig

/-! ## Local constancy for slot tests -/

namespace Rig

variable (H : Rig o)
include H

variable {X Y : K4} {e : Age}

theorem small (he : e.Valid b) (h : b.Lit X) (g : High o.wide (Y-X)) (a θ) :
    (screen o e).Also (a, θ, X) (a, θ, Y) :=
  (H.hours he).admits.sturdy.wide h (by
    change High _ (_ - _, _ - _, Y-X)
    rw [sub_self, sub_self]; exact .pair .zero (.pair .zero g))

omit H [FrameTheory] [E.Size] in
theorem one : (Age.dawn 1).Valid b :=
  Age.dawn_valid (by decide) (by omega)

theorem vault_to (h : Vault o X) (g : High o.wide (Y-X)) : Vault o Y := by
  have s := H.small one h.1 g 0 0
  have late : (Age.dawn 1).stage = .late := rfl
  rw [vault_iff late]
  exact ⟨s.lit.mp h.1, mt (s.open_slot h.1).mpr ((vault_iff late _).mp h).2⟩

omit H [FrameTheory] [E.Size] [Request] [Design] [Forecast] in
theorem nearby (X : K4) (p : ℝ) : ∀ᶠ Y in nhdsZ X, High p (Y-X) ∧ High p (X-Y) :=
  Filter.eventually_of_mem (disc_mem_nhdsZ p) fun _ h =>
    ⟨h, by rw [← neg_sub]; exact High.neg h⟩

theorem local_vault (X) : ∀ᶠ Y in nhdsZ X, Vault o Y ↔ Vault o X :=
  (nearby X o.wide).mono fun _ g =>
    ⟨fun v => H.vault_to v g.2, fun v => H.vault_to v g.1⟩

theorem reaches_to (hp : p.Right) {a θ} (h : p.Reaches (a, θ, X)) (g : High o.wide (Y-X)) :
    p.Reaches (a, θ, Y) :=
  (H.also hp (H.small (valid hp) (H.vault hp h).1 g _ _)).mp h

theorem local_reaches (hp : p.Right) (X) :
    ∀ᶠ Y in nhdsZ X, ∀ a θ, p.Reaches (a, θ, Y) ↔ p.Reaches (a, θ, X) :=
  (nearby X o.wide).mono fun _ g _ _ =>
    ⟨fun h => H.reaches_to hp h g.2, fun h => H.reaches_to hp h g.1⟩

theorem local_coin [Socket] [FourierTheory] [IntegrationTheory]
    (he : e.Valid b) (late : e.stage = .late) (X) :
    ∀ᶠ Y in nhdsZ X, ∀ w, CartInt w → coin o Y (eh w) = coin o X (eh w) ∨
      ∀ f, Cabin o e f → ∀ a, Clock.mode (f a) w Y = 0 := by
  filter_upwards [nearby X o.wide] with Y g w hw
  refine or_iff_not_imp_left.mpr fun ne _ hf a => not_ne_iff.mp fun hn => ne ?_
  obtain ⟨θ, h⟩ := exists_seat_of_mode hf.lifts hn
  have s := hf.spot (cart_label hw) h
  exact (H.coin_stable he late s (H.small he s.vault.1 g.2 _ _)).symm

theorem tube (h : b.Lit X) : X ∈ b.ann.tube :=
  ((H.geo.aperture.lit_iff X).mp h).1.tube H.r.ready.regular

theorem local_aperture (h : b.Lit X) (t) :
    ∀ᶠ Y in nhdsZ X, Age.Admit b t Y ↔ Age.Admit b t X := by
  let p := max 0 (b.f * D.Dial.room b.page)
  have step {A B} (v : b.Lit B) (g : High (p+b.w) (B-A)) (a : Age.Admit b t A) :
      Age.Admit b t B :=
    D.Dial.Admit.perturb a H.r.ready.regular (le_max_left ..) (mon_pos _).le
      ((ExactPrice.mon _).low.mono (le_max_right ..)) g (H.tube v)
  filter_upwards [nearby X o.wide, nearby X (p+b.w)] with Y g q
  exact ⟨ step h q.2, step ((H.small one h g.1 0 0).lit.mp h) q.1⟩

theorem local_day (X) (u : K) (p) :
    ∀ᶠ Y in nhdsZ X, Price p (o.a.cartDay Y - u) ↔ Price p (o.a.cartDay X - u) := by
  obtain ⟨w, c⟩ := exists_price (o.a.stretch*b.δ^2)⁻¹
  have step {A B} (g : High (p-w+b.w) (A-B)) (v : Price p (o.a.cartDay A-u)) :
      Price p (o.a.cartDay B-u) := by
    have a := ((Door.high_level H.r.ready.regular g).mul_price c).price
    rw [sub_add_cancel] at a
    convert v.add a using 1
    unfold Atlas.cartDay FieldData.day
    ring
  exact (nearby X _).mono fun _ g => ⟨step g.1, step g.2⟩

theorem local_choke (X) (h : b.Lit X) (j : ℕ) :
    ∀ᶠ Y in nhdsZ X, Age.Choke o.a j Y ↔ Age.Choke o.a j X := by
  filter_upwards [H.local_day X j (b.py (j+0.2)), H.local_aperture h (j+0.1)] with _ g q
  exact and_congr g q

end Rig
end

/-!
## Clasp terminal

Here we assemble the low results, given insurance (office
and geometric certifications, to be supplied separately).
-/

open ZoomCalc Place Aurora Rotate T.Glide
open scoped ArrayFast ZoomCalc.Tablet

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Zoom] [FrameTheory]
variable {b : Book} {o : Office b}

section
omit [Request] [Design] [Forecast] [E.Size] [FrameTheory]

theorem table_cover {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] (p : ℝ) :
    ∃ (t : Tablet) (l : t → A), Lifts l ∧ Function.Injective l ∧
      (∀ i, CartInt (l i)) ∧ (∀ x, CartInt x → Price p x → x ∈ Set.range l) := by
  let z := J.Zed.floor (mon (p-1))
  let l : (Cart.Index A → z.set) → A :=
    fun f => Cart.coord.symm (fun i => (f i).val.val)
  refine ⟨Tablet.of (Cart.Index A → z.set), l, ?_, ?_, ?_, ?_⟩
  · have g : Lifts (fun f : Cart.Index A → z.set => fun i => (f i).val.val) :=
      LiftsOn.pi fun i => J.Zed.lifts_val_iff.mpr (LiftsOn.id.apply i).val
    exact LiftsOn.linear g Cart.coord.symm.toLinearMap
  · intro f g h
    exact funext fun i =>
      Subtype.ext (J.Zed.val_injective (congrFun (Cart.coord.symm.injective h) i))
  · intro f i
    simpa [l] using (f i).val.int
  · intro x hx hp
    let v (i) : J.Zed := ⟨Cart.coord x i, hx i⟩
    have w (i) : v i ∈ z.set := by
      change (|v i|).val ≤ K.floor _
      apply (|v i|).int.le_floor_iff.mpr
      rw [J.Zed.val_abs]
      exact (((Cart.price_iff.mp hp) i).high (by linarith : p-1 < p)).abs_lt_mon.le
    exact ⟨fun i => ⟨_, w i⟩, Cart.coord.symm_apply_apply x⟩

end

variable [Socket]

section
omit [FrameTheory]

open scoped Classical in
theorem picks [GenericTheory] {e : Age} (L : Latch o e) (D : Boarding o e)
    {f} (hf : Cabin o e f) :
    ∃ (t : Tablet) (l : t → Label b.page),
      Lifts l ∧ (∀ i, CartInt (l i)) ∧ f = packetSum (fun i => pick (l i) f) := by
  obtain ⟨t, l, h, inj, int, covers⟩ := table_cover (A := Label b.page) (-o.wide)
  refine ⟨t, l, h, int, ?_⟩
  have hc : ∀ i, Cabin o e (pick (l i) f) := fun i => (L.pick_law _).closed hf
  have hl := L.lift_pick int h (fun _ => hf) (LiftsOn.post LiftsOn.id.snd hf.lifts)
  refine L.ext hf (L.tab hc hl) fun d r hr => ?_
  rw [L.out_tab hc hl]
  simp only [L.out_pick hf _ _ hr]
  by_cases z : f.seats d r = 0
  · simp [z]
  obtain ⟨i, rfl⟩ := covers r hr (D.price (hf.spot hr z))
  rw [tabInt_single i, ite_eq_left rfl]
  exact fun _ n => ite_eq_right ((inj.ne n).symm)

omit [Request] [Design] [Forecast] [E.Size] [Socket] in
theorem freeze_Y (w : Axis.Window) (z) (f : MF) :
    w.Y (fun _ => f (w.chart z)) z = w.Y f z := by
  rw [Axis.Window.Y, Axis.Window.Y, Axis.Window.metric, Axis.Window.metric]

omit [Socket] in
theorem face_iff {k y} : Face o k y ↔ ∀ x, o.plan.Cross k x (y x) := by
  constructor
  · intro h x w hw z hz e
    rw [← e, freeze_Y]
    exact h w hw z hz
  · intro h w hw z hz
    rw [← freeze_Y]
    exact h _ hw hz rfl

omit [Socket] in
theorem polar (T : o.plan.Polar) {k y} (hk : o.plan.Has k) (hn : o.plan.Has (-k))
    (a : o.plan.OnFace (-k) y) (b : o.plan.OnFace k (frost ∘ y))
    (c : Face o (-k) y) : Face o k (frost ∘ y) := by
  rw [face_iff]
  intro x
  rw [Function.comp_apply]
  by_cases p : x ∈ o.plan.face (-k)
  swap
  · rw [show y x = 0 from (a x p).mem, map_zero]; exact .zero
  by_cases q : x ∈ o.plan.face k
  swap
  · rw [show frost (y x) = 0 from (b x q).mem]; exact .zero
  have t := T hn (by rwa [neg_neg]) p (by rwa [neg_neg]) (A := y x)
    (face_iff.mp c x)
  rw [neg_neg] at t
  rw [frost_eq]
  exact t

end

/-- Insurance needed to construct the clasp. -/
structure Insurance (o : Office b) extends Rig o where
  sound : o.rig.Sound
  width : o.oracle.w = o.wide
  place {e : Age} : e.Valid b → o.rig.Place .bare o.ether (o.hearth e).space .wall
  polar : o.plan.Polar
  label_px {s : Show o.toJar} : s.Sound → ∀ {d k}, s.Speaks d k → ∀ t,
    (o.vignette.view d.2.2 k.code).label ((o.vignette.view d.2.2 k.code).emit t) = t
  pane_px {p : Pod o.toJar} : p.Right → ∀ {r x}, p.Title r x → ∀ {d ξ k}, p.Reach d ξ k →
    (o.vignette.view d.2.2 (p.stem r x).code).jac = (o.a.paneJac p.c k).map KC.ofK
  prism {e : Age} : e.Valid b → e.stage = .late → Prism o e
  widen {e e' : Age} : e.Valid b → e.stage = .late → e'.Valid b → e.Widens e' →
    (o.hearth e).space ≤ (o.hearth e').space

namespace Insurance

variable (H : Insurance o)
include H

theorem d_nn : 0 ≤ b.d := by eprice [H.r.tariff.f]

theorem w_le : 100*b.w ≤ b.d := by
  rw [H.r.ready.width, Book.fare]
  eprice [H.r.tariff.f]

variable [Axis.Theory]

theorem boarding {e : Age} (he : e.Valid b) (late : e.stage = .late) : Boarding o e where
  late := late
  canvas := (H.toRig.hours he).admits.payable.canvas
  stable := (H.place he).full.stable
  mean {f} hf i j := by
    convert (H.place he).mean (hf.has i j) using 1
    funext z
    exact (Clock.mean_map (fun _ => Matrix.entryLinearMap K KC i j) (f z.1) _).symm
  basic {f} hf a := Axis.Theory.fineM_basic (by
    intro i j
    convert (H.place he).fine (hf.has i j) a using 1
    funext z
    change f a z i j - _ = _ - _
    exact congrArg (_ - ·)
      (Clock.mean_map (fun _ => Matrix.entryLinearMap K KC i j) (f a) z.2).symm)
  wide := H.d_nn.trans H.wide
  entropy {X} _ := (H.sound.solid.entropy X (Set.mem_univ _)).mono (by
    rw [← H.width]
    linarith only [H.sound.cost, H.sound.solid.cost])
  dc := H.sound.safe.dc
  price s := (H.toRig.hours he).admits.affordable.price s.adm
  raw f l _ supp lift air :=
    (H.toRig.hours he).admits.payable.wide l lift
      (fun d n => ⟨(supp d n).vault.1, (supp d n).adm⟩) air

variable [Wire]

theorem key {e : Age} (he : e.Valid b) (late : e.stage = .late) : ClaspKey o e where
  toBoarding := H.boarding he late
  toDial := H.toRig.toDial he late
  neg := H.toRig.neg_spot he
  dye := H.toRig.neg_dye he
  polar := ClaspDesk.polar H.polar
  toPrism := H.prism he late

variable [ElemTheory]

theorem hall : Hall o where
  hd := H.d_nn
  hw := H.w_le
  wide := H.wide
  pane := H.pane
  clasp hn := H.key (Age.wage_valid hn (Nat.le_of_lt_succ (Fin.isLt _)) _) rfl
  counter hp := H.toRig.counter hp
  row hp _ _ t := H.toRig.row hp t
  base := H.toRig.base
  gate := H.toRig.gate
  liftWord := H.toRig.liftWord
  lifts hp _ _ _ hs hu ht := H.toRig.liftFees hp hs hu ht

variable [FourierTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] [ClockTheory] [RawTheory]

theorem clasp : Clasp o where
  latch he late := (H.key he late).latch he
  widen he late he' w _ hf :=
    { hf with has := fun i j => H.widen he late he' w _ (hf.has i j) }
  pin := H.toRig.pin
  box := H.hall.box
  file := H.hall.file
  looped hp := H.hall.loops hp

theorem awning : Awning o where
  vault := H.toRig.local_vault
  choke X h _ _ := H.toRig.local_choke X h _
  reaches := H.toRig.local_reaches
  steel := H.toRig.local_coin
  north_reach hp _ _ _ r := H.toRig.north_reach hp r
  north_note hp _ _ t _ _ _ r := H.toRig.north_note hp t r
  speaks hp _ _ t _ r := H.toRig.speaks hp t r
  label := H.label_px
  pane := H.pane_px
  step hp _ _ _ _ _ _ r s := H.toRig.measured hp r s
  picks he late := picks (H.clasp.latch he late) (H.boarding he late)

end Insurance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspDesk
