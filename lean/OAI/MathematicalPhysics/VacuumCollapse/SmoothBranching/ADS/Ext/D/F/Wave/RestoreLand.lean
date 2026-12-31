module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Restore.Board
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Restore.Clearing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.GRatesStaff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Case
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.SoftDoors
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveEchoWalls
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Shuttle.RestoreDuplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Landing

Geometric realization of the shuttle (both directions). And assembly of recovery
and settlement via exact chamber sizes on a usable gateway.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped DPrice XPay

open ZoomCalc T.Glide Spool Pict
open scoped Matrix ComplexConjugate FastAdd

variable [Request] [Design] [Forecast] [Zoom]

namespace Locate

namespace Geometry

section
variable {c : Chance} (v : c.Valid) {x : K}

theorem bed_of_work (work : c.emit.workX x) (hx : 0 ≤ x) : c.Bed x :=
  ⟨Fuzzy.of_le (le_trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) c.boxEnd_pos.le) hx),
    (c.emit.workX_iff.mp work).2⟩

include v

theorem work_window {u : K4} (h : c.emit.workX (u 2)) (a : c.emit.wake (u 2) (u 3)) :
    u ∈ c.box := by
  refine v.box_iff.mpr ⟨?_, a⟩
  rcases le_total 0 (u 2) with p|m
  · exact (bed_of_work h p).price
  · have := ((c.emit.wake_iff v).mp a).price (neg_nonneg.mpr m) (c.emit.base_price v _)
    simpa using! this.neg

theorem sun {u : K4} (bed : c.Bed (u 2)) (h : 0 ≤ u 2) : u ∈ c.box :=
  v.box_iff.mpr ⟨bed.price, v.wake_nonneg h _⟩

end

variable {f : Gateway} (u : f.Usable)
include u

theorem world : World f where
  omega := f.c.ω_pos
  chamber _ := u.won.chamber _
  bed := bed_of_work
  wake h := u.valid.wake_nonneg h _
  window := work_window u.valid
  angle {v} hv w hw := by
    have ht : 2 * f.c.η ≤ f.c.ω * 0.269 := by xpay f.c.y.pos []
    have hx := u.valid.radial_le f.center .regular (v 2) (v 3)
    have hx' : f.c.f * 11 ≤ Soft.cap f.c.emit := by
      change _ ≤ f.c.f * ADS.c 196
      xpay f.c.y.pos []
    have hy := u.valid.angular_le f.toKiosk.center270 hv.2
    have hy' : 0.266 * f.c.ω ≤ f.c.ω * 0.269 := by xpay f.c.y.pos []
    exact ⟨(mem_box.mp hw 0).mono ht, (mem_box.mp hw 1).mono ht,
      (mem_box.mp hw 2).mono (hx.trans hx'), (mem_box.mp hw 3).mono (hy.trans hy')⟩

omit u
open Filter

section
variable {c : Chance} (v : c.Valid)

/-- Despite its tiny negative tail the bed is in the emitting work set. -/
theorem work_of_bed {x} (bed : c.Bed x) : c.emit.workX x := by
  refine c.emit.workX_iff.mpr ⟨Fuzzy.of_le ?_, bed.2⟩
  have low : Low (2*c.db) (0.3 * c.d.Ldiam) := by
    simpa using (show Low 0 (0.3 : K) by
      norm_num; dprice []).mul c.L_exact.low
  have := (bed.price.neg.high (by xpay c.y.pos [])).abs_lt low
  rw [abs_of_pos (mul_pos (by norm_num : (0:K)<0.3) c.L_pos)] at this
  exact le_trans (le_abs_self _) this.le

include v

theorem cover : c.emit.work ⊆ c.b.pocketChart '' c.b.pocketBand :=
  fun _ h => Door.exists_pocket v.regular (v.halo_tube (c.emit.work_halo h))

theorem bed_band {u : K4} (bed : c.Bed (u 2)) : u ∈ c.b.pocketBand :=
  v.halo_band (c.emit.workX_halo (work_of_bed bed))

omit v in
theorem bed_nhds {u : K4} (bed : c.Bed (u 2)) : ∀ᶠ z in nhdsZ u, c.Bed (z 2) :=
  (disc_mem_nhdsZ (c.ω * 0.272)).mono fun _ d =>
    bed.step (high_pi_iff.mp d 2)

theorem metric {X} (h : X ∈ c.emit.work) : EE.Spot.IsMetricAt (Soft.venue c.emit) X := by
  have tube := v.halo_tube (c.emit.work_halo h)
  constructor
  · have hc := (v.regular.cart_reg.hol _ tube).linear (Algebra.linearMap K KC).mapMatrix
    exact Cal.niceM_zoom.mpr (hc.at_disc mem_disc_self)
  · exact (disc_mem_nhdsZ c.emit.wcart).mono fun Y d =>
      (v.regular.cart_symm (v.halo_tube (c.emit.work_halo (c.emit.work_wide v h d)))).map _
  · change ((algebraMap K KC).mapMatrix (c.b.gCart X)).det ≠ _
    rw [← RingHom.map_det]
    exact (map_ne_zero _).mpr (v.regular.cart_det tube).ne

omit v in
theorem bed_rock {z : Place} (h : c.Bed z.2.1) : z ∈ c.rock :=
  h.price.mono (by xpay c.y.pos [])

theorem taxi [PouchTheory] (r : c.Rock) {u : K4} (h : c.Bed (u 2)) : Taxi c u := by
  have b := bed_band v h
  have d : u ∈ Pouch.domain c.b :=
    v.regular.quiet_near (v.quiet_depth (h.price.high (by xpay c.y.pos [])))
  have le : -(c.ω / 3000) ≤ -(1e3 * geo c.y) := by norm_num; xpay c.y.pos []
  let p := Pouch.rates v.regular
  exact {
    omega := c.ω_pos
    sound := Pouch.sound v.regular b
    metric := metric v (by
      change c.emit.workX (c.b.level _)
      rw [Door.level_chart v.regular b]
      exact work_of_bed h)
    met := fun a => (bed_nhds h).mono fun x hx => by
      refine (Pouch.sound v.regular (bed_band v hx)).pull_cart.trans ?_
      rw [Function.comp_apply, Chance.met, r.pocket (u := x) (z := c.place a x) (bed_rock hx) rfl]
    matrix := (p.matrix_rate.val _ d _ mem_disc_self).mono le
    minv := (p.minv_rate.val _ d _ mem_disc_self).mono le
    vol := (p.volJac_rate.val _ d _ mem_disc_self).mono le
    vinv := (p.vinv_rate.val _ d _ mem_disc_self).mono le
  }

end

theorem velocity {c : Chance} (v : c.Valid) (i : Fin 4) :
    Price (-(2 * geo c.y)) (c.velocity i) := by
  refine price_prod_iff.mpr ⟨?_, (c.vel_xy i).mono (by xpay c.y.pos [])⟩
  rw [Chance.velocity_eq]
  fin_cases i
  · refine price_prod_iff.mpr ⟨?_, .zero⟩
    simpa using v.unit_price.mul v.red_exact.price
  all_goals exact Price.zero

include u

theorem hood_price {z w : Place} (h : w ∈ Hem.hood f z) :
    Price (0.4 * f.c.ω) (w.2.1 - z.2.1) ∧ Price (0.2 * f.c.ω) (w.2.2 - z.2.2) :=
  ⟨(mem_disc.mp h.2.1).price.mono (u.valid.normal_ge ..),
    (mem_disc.mp h.2.2).price.mono (u.valid.angular_ge ..)⟩

theorem trim : Restore.Trim f := fun _ _ h =>
  ⟨(hood_price u h).1.mono (by xpay f.c.y.pos []),
   (hood_price u h).2.mono (by xpay f.c.y.pos [])⟩

theorem sea [ArcTheory] : Hem.Sea f where
  good := u
  clear ℓ z rig glide := by
    obtain ⟨p, low⟩ := u.gliding_price rig glide
    exact ⟨low, p.mono (by xpay f.c.y.pos [])⟩
  glow _ := Road.hood_anti
  floor _ _ h := by
    obtain ⟨x,y⟩ := hood_price u h
    exact ⟨trivial, high_prod_iff.mpr ⟨x.high (by xpay f.c.y.pos []),
      y.high (by xpay f.c.y.pos [])⟩⟩
  lower _ h := Gateway.brush_hood u.valid.room (f.bed_subset h) _
  line z h i t ht := by
    have hv := ht.smul_price (velocity u.valid i)
    rw [← add_sub_cancel_left z (t • f.c.velocity i)] at hv
    have up := u.valid.angular_le f.toKiosk.center270 h.price
    exact ⟨hv.fst.mono (by xpay f.c.y.pos []),
      hv.snd.fst.mono ((u.valid.normal_le ..).trans (by xpay f.c.y.pos [])),
      hv.snd.snd.mono (up.trans (by xpay f.c.y.pos []))⟩

variable [ArcTheory] [ElemTheory] [PouchTheory]

theorem cabin : Cabin f where
  sea := sea u
  rock := u.rig.rock
  taxi := taxi u.valid u.rig.rock
  bedRock := bed_rock
  space _ rig := (u.space rig).at_disc mem_disc_self
  work_near h t ht := f.c.emit.workX_perturb h (by
    rw [add_sub_cancel_left]
    exact ht.mono (show f.c.ω * 0.272 ≤ _ by xpay f.c.y.pos []))
  clear {w} h pos := by
    have le : -(f.c.emit.neg (w 3)/2) ≤ w 2 :=
      (neg_nonpos.mpr (half_pos (Frame.neg_pos _ u.valid _)).le).trans pos
    filter_upwards [u.valid.wide_box.near (sun u.valid h pos),
      f.c.emit.ramp_near_one u.valid le] with v hv eq
      using ⟨hv, fun _ => hv, eq⟩

theorem floor [Shuttle.Theory] : Restore.Floor f where
  cabin := cabin u
  whole := Shuttle.Theory.whole u
  runs h bed _ hn _ := by
    let r := u.valid.room
    have e := Road.hood_radial (r := f.road) h
    exact ⟨((u.stage_bed _).stable bed h hn).symm, Road.Dorm.move r (e.symm r), Road.Dorm.move r e⟩
  steady {z} bed := by
    filter_upwards [Road.Stage.hood_near (R := f.road) (w := .regular) (p := z)]
      with _ h using (u.stage_bed _).roll_eq bed h
  rig bed _ h := ⟨f.bed_subset bed, (u.won.chamber _).mem.mp h⟩
  beds bed := (bed_nhds bed).mono fun _ => bed_band u.valid
  box _ := u.valid.box_pocket
  sun := sun u.valid
  mid_band h _ := u.valid.box_pocket h
  sound := Pouch.sound u.valid.regular
  cover := cover u.valid

theorem setup [Block] [Soft.Hand] : Setup f where
  world := world u
  cabin := cabin u
  soft := Soft.Hand.recover u.valid
  door {b U} w e goal := by
    let V := {x | f.c.emit.workX (x 2) ∧ f.c.b.pocketChart x ∈ U}
    refine ⟨by xpay b.c.y.pos [], V, ⟨?_, fun h => h.2, ?_⟩, ?_⟩
    · dsimp only [V]
      rw [e]
      rcases goal with rfl | rfl
      · exact w.roi_top .emit
      · exact w.outside_top .emit
    · rintro X ⟨h,m⟩
      obtain ⟨v,bv,rfl⟩ := cover u.valid m
      change f.c.emit.workX (f.c.b.level _) at m
      rw [Door.level_chart u.valid.regular bv] at m
      exact ⟨v,⟨m,h⟩,rfl⟩
    · dsimp only [V]
      rw [e]
      rintro v ⟨h,-⟩ a
      have bv := w.chance.halo_band (b.c.emit.workX_halo h)
      have m : b.c.b.pocketChart v ∈ b.carriage :=
        b.work_carriage .emit (by
          change b.c.emit.workX (b.c.b.level _)
          rw [Door.level_chart w.chance.regular bv]
          exact h)
      change _ =ᶠ[_] b.blank.venue a
      rw [w.valid.venue]
      exact (disc_mem_nhdsZ b.c.F75).mono fun _ d =>
        (w.venue_carriage (w.carriage_width m d) a).symm

end Geometry
end Locate
namespace Shuttle
open Locate.Geometry

/-! ## Duplex across the pocket -/

def Side.k : Side → Case
  | .cov => .cov
  | .den => .den

variable {f : Gateway} (g : f.Usable) (s : Side)
variable {F : TLine} {u : K4} {n : ℕ} {p : Place} {ℓ : f.register.Label} {t : K}

omit [Request] [Design] [Forecast] in
theorem go (b : Ann K) (u m) : fwd s b u m = s.k.fwd b u m := by
  cases s
  · exact (Case.fwd_cov ..).symm
  · exact (Case.fwd_den ..).symm

omit [Request] [Design] [Forecast] in
theorem pull_eq (b : Ann K) (m u) :
    pull s b m u = s.k.fwd b u (m (b.pocketChart u)) :=
  (by cases s <;> rfl : pull s b m u = fwd s b u (m (b.pocketChart u))).trans (go ..)

theorem read_eq (z) : read s f F t z =
    s.k.fwd f.c.b (mid z.2.2) (F (pack t z.1 (Spool.sky z)) (f.c.b.pocketChart (mid z.2.2))) := by
  rw [← pull_eq]
  cases s <;> rfl

section
variable [Geo.StaffTheory]
include g

theorem reach (sync : Sync f.c.emit F) (hu : u ∈ f.c.b.pocketBand) (θ a) :
    pull s f.c.b (F (pack t θ a)) u = read s f F t (eval f.c θ a u) := by
  let d : Sky := ![f.c.b.pocket u 0, f.c.b.pocket u 1, 0]
  let v := mid (f.c.place a u)
  have hv : v ∈ f.c.b.pocketBand := hu
  have ha : Spool.sky (eval f.c θ a u) = still d + a := by
    ext i; fin_cases i <;> simp [Spool.sky, eval, still, d, Chance.place]
  have wheel : d.turn = Geo.wheel f.c.b (u 0) (u 1) := rfl
  have he : f.c.b.pocketChart u = (Geo.wheel f.c.b (u 0) (u 1)).pos (f.c.b.pocketChart v) := by
    rw [← Geo.Spring.slide_chart g.valid.regular hv]
    congr 1
    ext i; fin_cases i <;> simp [slide, v, mid, Chance.place]
  rw [pull_eq, read_eq, ha, pack, pack, sync.turn, Rotate.Iso.pull, wheel]
  rw [s.k.fwd_wheel g.valid.regular hv hu he, he]
  rfl

variable [PouchTheory]

theorem duplex (sync : Sync f.c.emit F) (hu : u ∈ f.c.b.pocketBand) :
    Duplex f F t (read s f F t) u (s.k.fwd f.c.b u) (s.k.back f.c.b u) where
  inv := s.k.back_fwd g.valid.regular hu
  reach _ _ := by rw [← pull_eq, reach g s sync hu]

end

abbrev zeroSky (p : Place) := Spool.sky (origin p)

theorem center (c : Chance) (p : Place) : c.place (zeroSky p) (mid p) = p :=
  congrArg (fun z => z.2.2) (Spool.eval_sky c (origin p))

def zipper : Cyl →ₗ[K] (Sky × K4) where
  toFun z := (Spool.sky z, mid z.2.2)
  map_add' _ _ := by ext i <;> fin_cases i <;> simp [Spool.sky, mid]
  map_smul' _ _ := by ext i <;> fin_cases i <;> simp [Spool.sky, mid]

abbrev Square (f : Gateway) (p : Place) :=
  (f.road.width .regular (mid p)).radial = f.c.normalWidth f.center .regular p.2.1

include g

theorem slab_geo {a z} (h : z ∈ (f.road.width .regular u).slab a u) :
    z.2 ∈ disc (1e3 * geo f.c.y) u :=
  disc_anti (by norm_num; xpay f.c.y.pos []) (g.valid.cart_disc _ _ _ h.2)

theorem domain (h : u ∈ f.c.box) : u ∈ Pouch.domain f.c.b :=
  Case.of_high g.valid.regular (h.2.high (by xpay f.c.y.pos []))

omit g
structure Feed (f : Gateway) (n : ℕ) (F : TLine) : Prop where
  sync : Sync f.c.emit F
  weft (i j) : Weft f n (component F i j)

theorem packet_feed (h : Packet f n F) : Feed f n F :=
  ⟨h.sync, fun i j => (h.patch i j).toWeft⟩

namespace Feed
variable (h : Feed f n F)
include h

theorem lift : Lifts (Function.uncurry F) :=
  LiftsOn.matrix fun i j => (h.weft i j).lifts

theorem ctrl (z) : Hol (fun r => read s f F r z) (disc 0 t) := by
  simp_rw [read_eq]
  exact (show Hol _ _ from hol_matrix_iffZ.mpr fun i j =>
    (h.weft i j).ctrl t _ _ _).linear ((s.k.fwd _ _).restrictScalars K)

variable [Geo.StaffTheory] [PouchTheory] [FourierTheory]
include g

theorem carries (hu : u ∈ f.c.box) (a) :
    Duplex.Carrier f n (read s f F t) (f.c.place a u) :=
  (duplex g s h.sync (g.valid.box_pocket hu)).carries g.won.keyed h.weft hu a

theorem hums (b : mid p ∈ f.c.box) : Duplex.Carrier f n (read s f F t) p := by
  rw [← center f.c p]
  exact h.carries g s b _

theorem band (hu : u ∈ f.c.box) (θ a ℓ) :
    pull s f.c.b (proj f F ℓ t θ a) u =
      f.road.stage ℓ (f.road.band ℓ (read s f F t)) (eval f.c θ a u) := by
  rw [pull_eq]
  exact (duplex g s h.sync (g.valid.box_pocket hu)).stage g.won.keyed (h.carries g s hu a) θ ℓ

theorem forward (hu : u ∈ f.c.box) (a ℓ) :
    f.road.band ℓ (read s f F t) (f.c.place a u) =
      s.k.fwd f.c.b u (envelope f F t 0 ℓ a u) :=
  (duplex g s h.sync (g.valid.box_pocket hu)).forward g.won.keyed (h.carries g s hu a) ℓ

theorem band_hol [ArcTheory] [ElemTheory] (tk : f.road.Tickets ℓ)
    (b : mid p ∈ f.c.box) (e : Square f p) :
    Hol (f.road.band ℓ (read s f F t)) (f.road.hood .regular p) := by
  have he : Hol (fun z : Sky × K4 => envelope f F t 0 ℓ z.1 z.2)
      ((f.road.width .regular (mid p)).slab (zeroSky p) (mid p)) :=
    hol_matrix_iffZ.mpr fun i j => ((h.weft i j).sings t).hol tk b _ _
  have hf := s.k.hol_fwd g.valid.regular (domain g b) Hol.id.snd
    (fun _ => slab_geo g) he
  have hz : Hol (fun q => (zeroSky q, mid q)) (f.road.hood .regular p) :=
    ((Hol.const 0).pair ((Hol.const 0).pair Hol.id)).linear zipper
  refine (hf.comp hz (fun _ => Road.section_slab (R := f.road) e)).congr ?_
  intro q hq
  have bq : mid q ∈ f.c.box :=
    Road.slab_box (R := f.road) g.valid b (Road.section_slab (R := f.road) e hq)
  have eq := h.forward (t := t) g s bq (zeroSky q) ℓ
  rw [center] at eq
  exact eq.symm
end Feed

omit [Request] [Design] [Forecast] in
theorem rotate_mid (p : Place) (y) : mid (p + (0, 0, y)) = mid p + ![0,0,0,y] := by
  ext i; fin_cases i <;> simp [mid]

include g

theorem read_deck [Geo.StaffTheory] {z : Cyl} {y}
    (hz : mid z.2.2 ∈ f.c.b.pocketBand) (hy : f.c.DeckY y) :
    read s f F t (z + (0, 0, 0, 0, y)) = read s f F t z := by
  have ht : Turn (y / f.c.b.a) := by
    obtain ⟨r,hr,rfl⟩ := hy
    rwa [mul_comm, mul_div_cancel_right₀ _ g.valid.annFee_exact.low.ne_zero]
  have he := Geo.Spring.shift_chart g.valid.regular hz 0 0 ht
  rw [← rotate_mid, Geo.Spring.wheel_zero] at he
  simp at he
  have hz' : mid (z.2.2 + (0,0,y)) ∈ f.c.b.pocketBand := by
    simp only [Ann.pocketBand, mid, Set.mem_ofPred_eq, Matrix.cons_val_two,
      Prod.snd_add, Prod.fst_add, add_zero]
    exact hz
  rw [read_eq, read_eq]
  simp [Spool.sky, he, s.k.fwd_deck g.valid.regular hz' hz he]

theorem lift_read [PouchTheory] {A R : Type} [Reps A R] {S : Set A}
    {t : A → K} {z : A → Cyl} (lt : LiftsOn t S) (lz : LiftsOn z S)
    (d : Set.MapsTo (fun a => mid (z a).2.2) S (Pouch.domain f.c.b))
    (l : Lifts (Function.uncurry F)) : LiftsOn (fun a => read s f F (t a) (z a)) S := by
  simp_rw [read_eq]
  have zip := lz.linear zipper
  exact s.k.lifts_fwd g.valid.regular zip.snd d
    ((((lt.pair (lz.fst.pair zip.fst)).post lift_pack).pair
      ((Pouch.rates g.valid.regular).chart.lifts.comp zip.snd d)).post l)

theorem bench_box (h : p ∈ f.bench) : mid p ∈ f.c.box :=
  Gateway.box_of_act (f := f) g.valid h

theorem Feed.bench [Geo.StaffTheory] [PouchTheory] [FourierTheory] [ArcTheory] [ElemTheory]
    (h : Feed f n F) : f.Tunes n (read s f F t) where
  wheels := {
    hums := fun _ hp => h.hums g s (bench_box g hp)
    hol := fun p hp _ tk => h.band_hol g s tk (bench_box g hp)
      (Gateway.radial_of_zone (f := f) (u := mid p) g.valid (.inl hp) _)
  }
  lift := lift_read g s (.const t) .id (fun _ hp => domain g (bench_box g hp)) h.lift
  deck hp := read_deck g s (g.valid.box_pocket (bench_box g hp))
  solo := by simp

omit g

/-! ## Gathering -/

namespace Gather

abbrev tone (f : Gateway) (F : TLine) (ℓ : f.register.Label) (t) :=
  f.road.band ℓ (read .den f F t)

abbrev veil (f : Gateway) (p : Place) :=
  f.c.emit.ramp p.2.1 p.2.2

theorem inside (b : mid p ∈ f.c.box) :
    gather f F ℓ t p = veil f p • tone f F ℓ t p := ite_eq_left b

theorem out (b : mid p ∉ f.c.box) :
    gather f F ℓ t p = 0 := ite_eq_right b

theorem parts (h : gather f F ℓ t p ≠ 0) :
    mid p ∈ f.c.box ∧ veil f p ≠ 0 ∧ tone f F ℓ t p ≠ 0 := by
  have b := of_not_not (fun hb => h (out hb))
  rw [inside b] at h
  exact ⟨b, left_ne_zero_of_smul h, right_ne_zero_of_smul h⟩

include g

theorem full (bed : f.c.Bed p.2.1) (hx : 0 ≤ p.2.1) :
    gather f F ℓ t p = tone f F ℓ t p := by
  have v : veil f p = 1 :=
    f.c.emit.ramp_one g.valid ((neg_nonpos.mpr (half_pos (f.c.emit.neg_pos g.valid _)).le).trans hx)
  rw [inside (sun g.valid bed hx), v, one_smul]

theorem span (v : veil f p ≠ 0) :
    -1e-8 * f.c.boxEnd ≤ p.2.1 ∧ f.c.emit.wake p.2.1 p.2.2 := by
  have lo := lt_of_not_ge (fun h => v (f.c.emit.ramp_zero g.valid h))
  refine ⟨le_trans ?_ lo.le, (f.c.emit.wake_iff g.valid).mpr (Fuzzy.of_le ?_)⟩
  · rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (f.c.emit.floor_bounds g.valid _).2 (by norm_num))
  · exact (neg_le.mp lo.le).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (f.c.emit.floor_pos g.valid _).le)

variable (h : Packet f n F)
include h

theorem work (m : mid p ∈ f.c.b.pocketBand) (ne : tone f F ℓ t p ≠ 0) : f.c.emit.workX p.2.1 := by
  by_contra hw
  have zero (x) : read .den f F t (f.road.spin (origin p) x) = 0 := by
    rw [read_eq, Function.notMem_support.mp
      (fun hne => (?_ : _ ∉ f.c.emit.work) (h.fresh _ hne)), map_zero]
    change ¬ f.c.emit.workX (f.c.b.level (f.c.b.pocketChart (mid p)))
    rw [Door.level_chart g.valid.regular m]
    exact hw
  exact ne (by unfold tone Road.band; simp_rw [zero, fourierCoeffZ_zero, smul_zero])

theorem bed (ne : gather f F ℓ t p ≠ 0) : f.c.Bed p.2.1 := by
  obtain ⟨b,v,n⟩ := parts ne
  exact ⟨Fuzzy.of_le (span g v).1, (f.c.emit.workX_iff.mp (work g h (g.valid.box_pocket b) n)).2⟩

/-- Remove the external box decision over the entire pocket-band. -/
theorem formula (m : mid p ∈ f.c.b.pocketBand) :
    gather f F ℓ t p = veil f p • tone f F ℓ t p := by
  by_cases b : mid p ∈ f.c.box
  · exact inside b
  · rw [out b]
    symm
    by_contra ne
    exact b (work_window g.valid (work g h m (right_ne_zero_of_smul ne))
      (span g (left_ne_zero_of_smul ne)).2)

open ZoomCalc.LiftsOn renaming id → lid in
theorem lift [ArcTheory] [ElemTheory] [FourierTheory] [PouchTheory] :
    Lifts (fun x : _ × K × Place => gather f F x.1 x.2.1 x.2.2) := by
  refine LiftsOn.glue₂ (DetectOn.highK lid.snd.snd.snd.fst (2*geo f.c.y))
    (DetectOn.not_priceK lid.snd.snd.snd.fst (f.c.ω * 0.270)) ?_ ?_ ?_
  · exact fun x _ => or_iff_not_imp_right.mpr fun hx => (not_not.mp hx).high (by xpay f.c.y.pos [])
  · let S := {x : f.register.Label × K × Place | x ∈ Set.univ ∧ High (2*geo f.c.y) x.2.2.2.1}
    have d x (hx : x ∈ S) : mid x.2.2 ∈ Pouch.domain f.c.b :=
      Case.of_high g.valid.regular hx.2
    have b : LiftsOn (fun x => tone f F x.1 x.2.1 x.2.2) S :=
      g.benched.lift_band lid.fst lid.snd.snd (lift_read g .den lid.fst.snd.fst
        (lid.snd.fst.pair (lid.snd.snd.pair lid.fst.snd.snd)) (fun _ hz => d _ hz.1)
        (packet_feed h).lift)
    exact ((lid.snd.snd.snd.post (f.c.emit.ramp_lifts g.valid)).smul b).congr fun x hx =>
      (formula g h (Case.band g.valid.regular (d _ hx))).symm
  · exact (LiftsOn.const 0).congr fun _ hx => (out (fun hb => hx.2 hb.2)).symm

omit g in
theorem symm : (gather f F ℓ t p).IsSymm := by
  by_cases b : mid p ∈ f.c.box
  · rw [inside b]
    refine Matrix.IsSymm.smul (Duplex.band_symm ?_) _
    intro x
    rw [Road.wheel, read_eq]
    exact Case.fwd_symm _ _ _ (h.symm ..)
  · rw [out b]; exact Matrix.isSymm_zero

omit h in
theorem mates {G : TLine} (pair : Pict.Pair F G) :
    Mates f (gather f F) (gather f G) := by
  intro ℓ _ t
  funext p
  rw [ED.barLane]
  by_cases b : mid p ∈ f.c.box
  · have eq : tone f G (-ℓ) t p = (tone f F ℓ t p).map conj := by
      refine Duplex.band_pair g.won.keyed ?_
      intro x
      rw [Road.wheel, Road.wheel, read_eq, read_eq, ← Case.fwd_conj]
      congr 1; ext i j : 1; exact (pair ..).symm
    rw [inside b, inside b, eq]
    ext i j : 1
    simp
    simp [Algebra.smul_def]
  · rw [out b, out b]; simp

variable [Geo.StaffTheory]

theorem y_shift {y} (hy : f.c.DeckY y) (p : Place) :
    gather f F ℓ t (p + (0, 0, y)) = gather f F ℓ t p := by
  have py : (p + (0,0,y)).2.1 = p.2.1 := add_zero _
  by_cases b : f.c.Bed p.2.1
  · have m : mid p ∈ f.c.b.pocketBand := bed_band g.valid b
    have b' : f.c.Bed (p + (0,0,y)).2.1 := py.symm ▸ b
    rw [formula g h m, formula g h (bed_band g.valid b')]
    congr 1
    · unfold veil
      rw [py]
      obtain ⟨r,hr,rfl⟩ := hy
      exact f.c.emit.ramp_turn g.valid _ _ hr
    · refine Duplex.band_deck g.won (b.price.mono (by xpay f.c.y.pos [])) hy ?_
      funext x
      rw [Road.wheel, Road.wheel, ← read_deck g .den (z := f.road.spin (origin p) x) m hy]
      simp [Road.spin, origin]
  · refine Eq.trans (of_not_not fun ne => b (py ▸ bed g h ne)) ?_
    exact (of_not_not fun ne => b (bed g h ne)).symm

variable [PouchTheory] [FourierTheory]

theorem period (tk : f.road.Tickets ℓ) {q y}
    (hq : f.c.Loop q) (hy : f.c.DeckY y) (p : Place) :
    gather f F ℓ t (p + (q, 0, y)) = gather f F ℓ t p := by
  rw [show (q,0,y) = (q,0,0) + ((0,0,y) : Place) by simp, ← add_assoc, y_shift g h hy]
  let p' := p + (q, 0, 0)
  have tail : p'.2 = p.2 := add_zero _
  have m : mid p' = mid p := by rw [mid, tail]; rfl
  by_cases b : mid p ∈ f.c.box
  · rw [inside (p := p') (m.symm ▸ b), inside b]
    have ev : veil f p' = veil f p := by unfold veil; rw [tail]
    rw [ev]
    congr 1
    let d : Sky := ![q.1,0,q.2]
    have hd : f.road.Deck d := ⟨Geo.Spring.turn_zero,hq⟩
    have pp' : p' = f.c.place (d + zeroSky p) (mid p) := by rw [shift_place, center]; rfl
    have fp := (packet_feed h).forward (t := t) g .den b (zeroSky p) ℓ
    rw [center] at fp
    unfold tone
    rw [pp', (packet_feed h).forward g .den b, fp, add_comm d]
    congr 1
    ext i j : 1
    exact ((h.patch i j).sings t).deck tk b hd _ _
  · rw [out (p := p') (m.symm ▸ b), out b]

theorem dorm (tk : f.road.Tickets ℓ) (ne : gather f F ℓ t p ≠ 0) :
    f.road.Dorm ℓ p.2.1 := by
  obtain ⟨b,_,nt⟩ := parts ne
  let a := zeroSky p
  have nz : proj f F ℓ t 0 a (f.c.b.pocketChart (mid p)) ≠ 0 :=
    ((duplex g .den h.sync (g.valid.box_pocket b)).band_ne g.won.keyed
      ((packet_feed h).carries g .den b a) 0).mp (by rw [center]; exact nt)
  by_contra nd
  apply nz
  ext i j : 1
  exact of_not_not fun ne' => nd ((h.patch i j).dorm t (θ := 0) (a := a) tk b ne')

theorem ctrl : Hol (fun r => gather f F ℓ r p) (disc 0 t) := by
  by_cases b : mid p ∈ f.c.box
  · simp_rw [inside b]
    exact (Hol.const _).smul (Duplex.Carrier.ctrl g.won.keyed
      (fun _ => (packet_feed h).hums g .den b) (fun _ => (packet_feed h).ctrl _ _))
  · simp_rw [out b]; exact Hol.const _

theorem price {r} (pr : Price r F) : Price (r - f.c.ω) (gather f F ℓ) := by
  refine price_pi_iff.mpr fun t => price_pi_iff.mpr fun p => ?_
  by_cases b : mid p ∈ f.c.box
  · rw [inside b]
    have fee : 1e4 * geo f.c.y ≤ f.c.ω := by norm_num; xpay f.c.y.pos []
    refine ((f.c.emit.ramp_price ..).smul ((packet_feed h).hums g .den b |>.price
      (r := r - 1e4 * geo f.c.y) ?_)).mono (by rw [zero_add]; gcongr)
    intro x
    rw [Road.wheel, read_eq]
    exact Case.price_fwd _ g.valid.regular (domain g b) ((pr.apply _).apply _)
  · rw [out b]; exact .zero

variable (hn : n ≤ f.c.wall)
include hn

theorem plays (tk : f.road.Tickets ℓ) (ne : gather f F ℓ t p ≠ 0) :
    f.road.Plays n p ℓ := by
  obtain ⟨b,_,nt⟩ := parts ne
  exact ((packet_feed h).hums g .den b).plays g.won.keyed hn tk nt

end Gather

namespace Gather
include g

theorem veil_low (x y) : Low (f.c.taperPrice x y) (max |x| (f.c.emit.neg y)) := by
  have l := (g.valid.taper_exact x y).low
  rcases le_total x (f.c.emitFloor y) with h|h
  · rw [max_eq_right h] at l
    have l' : Low (f.c.taperPrice x y) (f.c.emit.neg y) := by
      simpa only [zero_add] using! (show Low 0 (1e-8 : K) by norm_num; dprice []).mul l
    refine l'.of_abs_le ?_
    rw [abs_of_pos (f.c.emit.neg_pos g.valid _)]
    exact (le_max_right ..).trans (le_abs_self _)
  · rw [max_eq_left h] at l
    exact l.of_abs_le ((le_max_left ..).trans (le_abs_self _))

variable [ArcTheory] [ElemTheory]

theorem veil_hol (e : Square f p) : Hol (veil f) (f.road.hood .regular p) := by
  intro z a into
  have m t (ht : t ∈ delta) := (Road.section_slab (R := f.road) e (into ht)).2
  exact f.c.emit.ramp_arc g.valid a.snd.fst a.snd.snd (veil_low g p.2.1 p.2.2)
    (fun _ ht => Chance.Valid.taper_disc (m _ ht)) (fun _ ht => g.valid.angle_fee (m _ ht))

variable [PouchTheory] [Geo.StaffTheory] [FourierTheory]
variable (h : Packet f n F) (hn : n ≤ f.c.wall)
include h hn

/-- The decisive width match is needed only at a witness of activity. Such a witness forces
the road or y-zone geometry by activity of a *nonempty* slot. -/
theorem hol (slot : ℓ ∈ slots f) : Hol (gather f F ℓ t) (f.road.hood .regular p) := by
  by_cases c : ∀ q ∈ f.road.hood .regular p, gather f F ℓ t q = 0
  · exact (Hol.const _).congr fun q hq => (c q hq).symm
  push Not at c
  obtain ⟨q,hq,ne⟩ := c
  rw [← Road.hood_eq (r := f.road) g.valid.room hq]
  have b := (parts ne).1
  have e : Square f q :=
    g.won.radial_live (u := mid q) g.valid hn (plays g h hn slot.1 ne) slot.2 _
  refine ((veil_hol g e).smul ((packet_feed h).band_hol (t := t) g .den slot.1 b e)).congr ?_
  exact fun _ hz => (inside (Road.slab_box (R := f.road) g.valid b
    (Road.section_slab e hz))).symm

theorem fit (slot : ℓ ∈ slots f) : Fit f n ℓ (gather f F ℓ) where
  lane t := {
    lifts := ((LiftsOn.const ℓ).pair ((LiftsOn.const t).pair .id)).post (lift g h)
    symm := fun _ => symm h
    lane := {
      bed := bed g h
      live := plays g h hn slot.1
      hol := fun _ => hol g h hn slot
      period := period g h slot.1
    }
  }
  dorm _ _ := dorm g h slot.1
  ctrl _ _ := ctrl g h

theorem done : Gathered f n F where
  fit := fit g h hn
  lifts := (lift g h).mono (Set.subset_univ _)
  band _ _ _ := full g
  price pr _ _ := price g h pr

end Gather

/-! ## Playback -/

namespace Stock

variable {G H : Fleet f} {X : K4}

theorem out (hw : X ∉ f.c.emit.work) (k) : play f s G k X = 0 := ite_eq_right hw

variable [PouchTheory] [Geo.StaffTheory]
variable (h : Stock f n G) (hn : n ≤ f.c.wall)
include g h hn

theorem render (hu : u ∈ f.c.b.pocketBand) (k) :
    s.k.fwd f.c.b u (play f s G k (f.c.b.pocketChart u)) = motet G k u := by
  by_cases hw : f.c.b.pocketChart u ∈ f.c.emit.work
  · let P (m : KM) := ∀ v ∈ f.c.b.pocketBand, f.c.b.pocketChart v = f.c.b.pocketChart u →
      fwd s f.c.b v m = motet G k v
    have ex : ∃ m, P m := by
      refine ⟨s.k.back f.c.b u (motet G k u), fun v hv e => ?_⟩
      rw [go, s.k.fwd_deck g.valid.regular hv hu e, s.k.fwd_back g.valid.regular hu]
      exact h.deck g hn hu hv e.symm _ _
    rw [play, ite_eq_left hw, ← go]
    exact Classical.epsilon_spec ex u hu rfl
  · rw [out s hw, map_zero]
    symm
    by_contra ne
    apply hw
    change f.c.emit.workX (f.c.b.level _)
    rw [Door.level_chart g.valid.regular hu]
    exact work_of_bed (h.bed g.won ne)

theorem image (hu : u ∈ f.c.b.pocketBand) (k) :
    play f s G k (f.c.b.pocketChart u) = s.k.back f.c.b u (motet G k u) := by
  rw [← h.render g s hn hu, s.k.back_fwd g.valid.regular hu]

theorem pull_play (hu : u ∈ f.c.b.pocketBand) (θ a) :
    pull s f.c.b (play f s G (pack t θ a)) u = convoy f G t (eval f.c θ a u) := by
  rw [pull_eq, h.render g s hn hu]; rfl

theorem read_play {z} (m : mid z.2.2 ∈ f.c.b.pocketBand) :
    read s f (play f s G) t z = convoy f G t z := by
  rw [read_eq, ← pull_eq, h.pull_play g s hn m, eval_sky]

theorem play_symm : Symm (play f s G) := by
  intro k X
  by_cases hw : X ∈ f.c.emit.work
  · obtain ⟨u,hu,rfl⟩ := cover g.valid hw
    rw [h.image g s hn hu]
    exact Case.back_symm _ _ _ (h.symm g.won ..)
  · rw [out s hw]; exact Matrix.isSymm_zero

theorem pair (h' : Stock f n H) (mates : Mates f G H) : Pict.Pair (play f s G) (play f s H) := by
  intro k X i j
  by_cases hw : X ∈ f.c.emit.work
  · obtain ⟨u,hu,rfl⟩ := cover g.valid hw
    have c : motet H k u = (motet G k u).map conj := mates.convoy_eq g.won _ _
    rw [h.image g s hn hu, h'.image g s hn hu, c, Case.back_conj]; rfl
  · rw [out s hw, out s hw]; simp

theorem shallow {k} (ne : play f s G k X ≠ 0) :
    High (2 * geo f.c.y) (f.c.b.level X) := by
  obtain ⟨u,hu,rfl⟩ := cover g.valid (of_not_not fun nx => ne (out s nx _))
  rw [Door.level_chart g.valid.regular hu]
  rw [h.image g s hn hu] at ne
  have nm : motet G k u ≠ 0 := fun e => ne (by rw [e, map_zero])
  have b : f.c.Bed (u 2) := h.bed g.won nm
  exact b.price.high (by xpay f.c.y.pos [])

theorem play_price {r} (pr : ∀ ℓ ∈ slots f, Price r (G ℓ)) :
    Price (r - f.c.ω) (play f s G) := by
  refine price_pi_iff.mpr fun k => price_pi_iff.mpr fun X => ?_
  by_cases ez : play f s G k X = 0
  · rw [ez]; exact .zero
  obtain ⟨u,hu,rfl⟩ := cover g.valid (of_not_not fun nx => ez (out s nx _))
  have d := h.shallow g s hn ez
  rw [Door.level_chart g.valid.regular hu] at d
  rw [h.image g s hn hu]
  exact (Case.price_back _ g.valid.regular (Case.of_high g.valid.regular d)
    ((price g.won pr).apply _ |>.apply _)).mono (by gcongr; norm_num; xpay f.c.y.pos [])

theorem width [Geo.Locate] [GenericTheory] [ArcTheory] [ElemTheory] :
    Width f.c.F75 (play f s G) where
  lifts := s.k.lifts_of_fwd g.valid.regular (fun _ => h.shallow g s hn)
    (((h.motet_uniform g hn).lifts.mono (Set.subset_univ _)).congr fun _ d =>
      (h.render g s hn (Case.band g.valid.regular d.2) _).symm)
  hol z := by
    rw [disc_prod]
    refine s.k.hol_of_fwd g.valid.regular (by xpay f.c.y.pos [])
      (fun _ _ => h.shallow g s hn) ?_ _
    intro u hu
    refine (((h.motet_uniform g hn).hol (z.1,u)).mono ?_).congr ?_
    · rw [disc_prod]
      exact Set.prod_mono
        (disc_anti (by unfold film; xpay f.c.y.pos []))
        (disc_anti (by unfold film; xpay f.c.y.pos []))
    · intro w d
      have hi :=
        (((mem_disc.mp d.2).apply 2).mono (show 2 * geo f.c.y ≤ _ by xpay f.c.y.pos [])).add hu
      rw [Pi.sub_apply, sub_add_cancel] at hi
      exact (h.render g s hn (Case.band g.valid.regular (Case.of_high g.valid.regular hi)) _).symm

omit h hn [PouchTheory] [Geo.StaffTheory] in
theorem offset (a : Sky) : ∃ x y, a.turn = Geo.wheel f.c.b x y ∧
    ∀ θ b u, eval f.c θ (still a + b) u = eval f.c θ b (slide x y u) := by
  have hp := g.valid.regular.pocketUnit_pos.ne'
  have hr := g.valid.red_exact.low.ne_zero
  obtain ⟨x,hx⟩ : ∃ x, x * f.c.b.pocketUnit * f.c.b.red = a 0 :=
    ⟨a 0 / f.c.b.red / f.c.b.pocketUnit, by rw [div_mul_cancel₀ _ hp, div_mul_cancel₀ _ hr]⟩
  obtain ⟨y,hy⟩ : ∃ y, y * f.c.b.pocketUnit / 3 = a 1 :=
    ⟨a 1 * 3 / f.c.b.pocketUnit, by rw [div_mul_cancel₀ _ hp]; norm_num⟩
  refine ⟨x,y,by rw [Sky.turn, Geo.wheel, hx, hy], fun θ b u => ?_⟩
  rw [eval, Chance.place, eval, Chance.place, Geo.Spring.slide_pocket, hx, hy]
  simp [slide, still, add_assoc]

omit g h hn [PouchTheory] [Geo.StaffTheory] in
theorem slid (hu : u ∈ f.c.b.pocketBand) (x y) : slide x y u ∈ f.c.b.pocketBand := by
  simpa [Ann.pocketBand, slide] using! hu

theorem sync : Sync f.c.emit (play f s G) where
  turn r a b := by
    obtain ⟨x,y,he,ee⟩ := offset g a
    funext X
    rw [Rotate.Iso.pull, he]
    by_cases hx : X ∈ f.c.b.pocketChart '' f.c.b.pocketBand
    · obtain ⟨u,hu,rfl⟩ := hx
      apply s.k.fwd_injective g.valid.regular hu
      rw [h.render g s hn hu, ← s.k.fwd_slide g.valid.regular hu,
        ← Geo.Spring.slide_chart g.valid.regular hu, h.render g s hn (slid hu x y)]
      exact congrArg (convoy f G (r 1)) (ee (r 0) b u)
    · have ho : (Geo.wheel f.c.b x y).pos X ∉ f.c.emit.work := by
        intro hw
        obtain ⟨u,hu,e⟩ := cover g.valid hw
        exact hx ⟨_, slid hu (-x) (-y), by rw [Geo.Spring.slide_chart g.valid.regular hu,
          ← Geo.Spring.wheel_symm, e, Rotate.Iso.pos_symm_pos]⟩
      rw [out s (fun hw => hx (cover g.valid hw)), out s ho]
      simp [Rotate.Iso.unmat]
  beat ha r b := by
    funext X
    by_cases hw : X ∈ f.c.emit.work
    · obtain ⟨u,hu,rfl⟩ := cover g.valid hw
      apply s.k.fwd_injective g.valid.regular hu
      rw [h.render g s hn hu, h.render g s hn hu]
      exact h.beat g hn ha _ _ _
    · rw [out s hw, out s hw]

theorem ctrl_play (t θ a X) :
    Hol (fun r => play f s G (pack r θ a) X) (disc 0 t) := by
  by_cases hw : X ∈ f.c.emit.work
  · obtain ⟨u,hu,rfl⟩ := cover g.valid hw
    simp_rw [h.image g s hn hu]
    exact (h.ctrl g.won t (eval f.c θ a u)).linear ((s.k.back _ _).restrictScalars K)
  · simp_rw [out s hw]; exact Hol.const _

theorem theta_play [ElemTheory] (t θ a X) :
    Hol (fun r => play f s G (pack t r a) X) (disc 0 θ) := by
  by_cases hw : X ∈ f.c.emit.work
  · obtain ⟨u,hu,rfl⟩ := cover g.valid hw
    simp_rw [h.image g s hn hu]
    exact (theta (G := G) g t θ (eval f.c θ a u).2.1 (f.c.place a u)).linear
      ((s.k.back _ _).restrictScalars K)
  · simp_rw [out s hw]; exact Hol.const _

theorem duplex_play (hu : u ∈ f.c.b.pocketBand) :
    Duplex f (play f s G) t (convoy f G t) u (s.k.fwd f.c.b u) (s.k.back f.c.b u) where
  inv := s.k.back_fwd g.valid.regular hu
  reach _ _ := h.render g s hn hu _

variable [FourierTheory]

theorem band_play (tk : f.road.Tickets ℓ) (m : mid p ∈ f.c.b.pocketBand) :
    f.road.band ℓ (read s f (play f s G) t) p = pad G ℓ t p := by
  rw [← h.band g.won hn tk]
  exact Road.band_congr (A := {p | mid p ∈ f.c.b.pocketBand})
    (fun _ => h.read_play g s hn) _ m

theorem score (tk : f.road.Tickets ℓ) (m : u ∈ f.c.b.pocketBand) (θ a) :
    envelope f (play f s G) t θ ℓ a u = s.k.back f.c.b u
      (KC.phase (f.road.stamp ℓ * θ) • pad G ℓ t (f.c.place a u)) := by
  rw [← h.band g.won hn tk]
  exact (h.duplex_play g s hn m).backward g.won.keyed (h.carries g.won ..) θ ℓ

theorem deck_play (tk : f.road.Tickets ℓ) (m : u ∈ f.c.b.pocketBand)
    {d} (hd : f.road.Deck d) (θ a) :
    envelope f (play f s G) t θ ℓ (a + d) u = envelope f (play f s G) t θ ℓ a u := by
  have loop : f.c.Loop (d 0, d 2) := hd.2
  rw [h.score g s hn tk m, h.score g s hn tk m, add_comm a, shift_place,
    (h.lane ..).period loop (deckY_zero _)]

omit hn [PouchTheory] [Geo.StaffTheory] [FourierTheory] in
theorem pad_hol : Hol (pad G ℓ t) (f.road.hood .regular p) := by
  by_cases e : ∀ q ∈ f.road.hood .regular p, pad G ℓ t q = 0
  · exact (Hol.const 0).congr fun q hq => (e q hq).symm
  push Not at e
  obtain ⟨q,hq,ne⟩ := e
  rw [← Road.hood_eq (r := f.road) g.valid.room hq]
  exact (h.lane ..).hol ((h.lane ..).bed ne)

variable [ArcTheory] [ElemTheory]

theorem score_hol (tk : f.road.Tickets ℓ) (b : u ∈ f.c.box) (θ a) :
    Hol (fun z => envelope f (play f s G) t θ ℓ z.1 z.2)
      ((f.road.width .regular u).slab a u) := by
  have i := Hol.id (U := (f.road.width .regular u).slab a u)
  have place : Hol (fun z => f.c.place z.1 z.2) ((f.road.width .regular u).slab a u) :=
    (((((i.snd.apply 0).mul (.const _)).mul (.const _)).add (i.fst.apply 0)).pair
      (i.fst.apply 2)).pair ((i.snd.apply 2).pair (i.snd.apply 3))
  have pa := (h.pad_hol (ℓ := ℓ) (t := t) g).comp place
    (fun _ => Road.slab_place (R := f.road) g.valid)
  have mul := pa.linear (KC.phase (f.road.stamp ℓ * θ) • LinearMap.id)
  refine (s.k.hol_back g.valid.regular (domain g b) Hol.id.snd
    (fun _ => slab_geo g) mul).congr ?_
  exact fun _ d => (h.score g s hn tk (g.valid.box_pocket
    (Road.slab_box (R := f.road) g.valid b d)) ..).symm

theorem sings (i j) :
    f.road.Sings n (Sweep.slice (component (play f s G) i j) t) := by
  refine Road.Sings.of_loop _ _ ?_ ?_ ?_
  · exact fun _ b θ _ => (h.duplex_play g s hn (g.valid.box_pocket b)).loop_hums
      g.won.keyed (h.carries g.won ..) θ i j
  · exact fun _ _ tk b θ a => (h.score_hol (t := t) g s hn tk b θ a).entryZ i j
  · exact fun _ _ _ tk b d θ a => congrArg (fun m => m i j)
      (h.deck_play (t := t) g s hn tk (g.valid.box_pocket b) d θ a)

variable [GenericTheory] [Geo.Locate]

theorem packet : Packet f n (play f s G) where
  symm := h.play_symm g s hn
  sync := h.sync g s hn
  patch i j := {
    lifts := (h.width g s hn).lifts.entry i j
    sings := fun _ => h.sings g s hn i j
    ctrl := fun t θ a X => (h.ctrl_play g s hn t θ a X).entryZ i j
    theta := fun t θ a X => (h.theta_play g s hn t θ a X).entryZ i j
    dorm := by
      intro t ℓ u θ a tk b ne
      have nz : proj f (play f s G) ℓ t θ a (f.c.b.pocketChart u) ≠ 0 :=
        fun ez => ne (congrArg (fun m => m i j) ez)
      have nb := ((h.duplex_play g s hn (g.valid.box_pocket b)).band_ne
        g.won.keyed (h.carries g.won ..) θ).mpr nz
      rw [h.band g.won hn tk] at nb
      exact (h.fits ℓ).dorm _ _ nb
    fresh := fun k _ ne => of_not_not fun nx => ne (congrArg (fun m => m i j) (out s nx k))
  }

theorem played : Played f n s G where
  packet := h.packet g s hn
  width := h.width g s hn
  pull_eq _ _ _ _ hu := h.pull_play g s hn hu _ _
  read_eq _ _ := h.read_play g s hn
  band slot _ _ m := by rw [h.band_play g s hn slot.1 m, pad, ite_eq_left slot]
  empty _ _ m := by rw [h.band_play g s hn (ticket_zero g.won) m, pad_zero]; rfl
  price := h.play_price g s hn

end Stock

/-! ## Shuttle assembly -/

public theorem make [ArcTheory] [ElemTheory] [FourierTheory] [GenericTheory]
    [PouchTheory] [Geo.StaffTheory] [Geo.Locate] : Theory where
  whole g := {
    eval := fun sync s _ θ a _ hu => reach g s sync hu θ a
    band := fun sync w s _ θ a _ hu => Feed.band g s ⟨sync,w⟩ hu θ a
    bench := fun sync w _ s _ => Feed.bench g s ⟨sync,w⟩
    gathered := fun hn h => Gather.done g h hn
    gather_mates := fun _ _ _ => Gather.mates g
    played := fun hn h s => h.played g s hn
    play_pair := fun hn h h' m s => h.pair g s hn h' m
  }

end Shuttle
end

/-! ## Assembly -/

section

open ZoomCalc

variable [Request] [Design] [Forecast] [Block]

public theorem makeRecover [Zoom] [ArcTheory] [ElemTheory] [PouchTheory] [Shuttle.Theory]
    [FourierTheory] [IntegrationTheory] [GenericAPI.FubiniTheory]
    [Geo.MeridianTheory] [Soft.Hand] : Recover where
  recovery u :=
    Locate.recovery_of (Locate.Geometry.setup u) (Shuttle.Theory.whole u)

open Silo Stage

variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext]

public theorem makeBoard
    [WalletTheory] [Clip.Valid]
    [ArcTheory] [ElemTheory] [PouchTheory] [Geo.MeridianTheory] [TransferTheory] [FilterTheory]
    [RawTheory] [HullTheory] [Logic.Theory]
    [∀ [Zoom], Shuttle.Theory] [∀ [Zoom], Recover] : Restore.Board where
  settle e x shop start := Restore.cleared
    (Locate.Geometry.floor x.toUsable) (Locate.Geometry.trim x.toUsable) x
    (e.symm ▸ Restore.pencils) (Recover.recovery x.toUsable) shop start

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Wave.makeRecover
  SmoothBranching.ADS.Ext.D.F.Wave.makeBoard
  SmoothBranching.ADS.Ext.D.F.Wave.Shuttle.make

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
