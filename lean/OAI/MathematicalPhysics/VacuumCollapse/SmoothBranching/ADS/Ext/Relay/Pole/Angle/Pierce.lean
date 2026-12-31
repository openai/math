module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.GreenIris
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Boiler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.AngleMixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Angle.Wedge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEmber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Yard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Angle.Train
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetSlipway
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastPrism
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Polar bearings in the relay

Using the gauge of polar alignment, predicting the polar chart,
and verifying clearance: see `Wedge`, `Train`, and compare ADS. Here we go all the way to the
actual calls.

We begin with some estimates on the environment:

* how spin precision relates to dawn width fees (and positivity);
* nominal metric conditions at births (ledger fixed;
  price zero widths on cap pairs);
* cases for the angle price preservation tests;
* optical reading by the time label through the lens.

Then single-day and mixed-ticket analysis through `Mixed`,
readings at an opening, prism probes, and assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Angle

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.Brace

section

open Ultra ZoomCalc Stage Silo ZoomCalc.BigZ

theorem pin_zero [Zoom] {x y : V4 K} (h : y ∈ disc 0 x) :
    ((0:K), y) ∈ disc 0 ((0:K), x) := by
  simpa [mem_disc, high_prod_iff] using h

theorem fixed_zero [Zoom] (f : K → V4 K → V4 K) {c}
    (h : Hol (fun x => f x.1 x.2) (disc 0 (0, c))) :
    Hol (f 0) (disc 0 c) := h.comp ((Hol.const 0).pair Hol.id) (fun _ => pin_zero)

/-! ## Optical reading -/

section
open DSL Stave
variable [Zoom]

theorem optical [Lens.Theory] {f : Half K} {F : Fan K} (fringe : f.fringe = F.fringe)
    {h r} (solo : f.shot.Solo h r) (a : Coord K) :
    f.wing.opt 0 a 0 = 1 := by
  have port : 0 < f.shot.port := (solo.meets 0).port_pos
  have zero : Lens.lens.mu f.shot 0 = 0 := by
    rw [Lens.Mechanism.mu, ((Lens.valid h r).fold solo).port (by rw [abs_zero]; exact port.le), mul_zero]
  have theta : f.wing.theta = fun l => F.bay.tile l / f.tau := by
    change (fun l => f.fringe.tile l / f.tau) = _
    rw [fringe]; rfl
  have dir : f.wing.direction a 0 = (0, Wing.unit 0) := by
    have d := (((Tip.id a.1 (Wing.unit 0).1).tile F.bay).divConst f.tau).val
    rw [Wing.direction, theta, d, Bay.tile, show (Wing.unit 0).1 1 = 0 from rfl, zero_div, zero_div]
  have time (l) : f.wing.u 0 l = l 0 := by
    change f.fringe.u (Lens.lens.mu f.shot 0) l = _
    rw [zero, fringe]
    simp [Geod.Fringe.u, Geod.Fringe.nu, Geod.Fringe.m, Fan.fringe]
  rw [Wing.opt, dir]
  apply HasDifZ.difZ
  let d : K × Coord K := (0, Wing.unit 0)
  refine (Tip.id (0, a) d).snd.fst.atIdx 0 |>.dif.congr_line ?_
  exact Filter.Eventually.of_forall fun t => by simp [d, time]

end

/-! ## Season -/

variable [Request] [Design] [Block]

theorem compare_s :
    (0:ℝ) < T.sVal ∧ (s 365 : ℝ) ≤ T.sVal ∧ T.sVal ≤ s 650 := by
  unfold T.sVal T.hVal T.εVal
  exact ⟨by eprice [], by eprice [], by eprice []⟩

variable [Forecast] [Zoom] [Desk] [Calendar]
local notation "β" => Calendar.dw * T.sVal

theorem spin_nonneg : 0 ≤ β :=
  mul_nonneg Calendar.dw_nonneg compare_s.1.le

theorem stamp610 : Price β (Calendar.scale ^ s 610) := by
  have e := season.nat (s 610)
  rw [← e]
  exact (Calendar.read_power _).2.exactPrice.price.mono
    (mul_le_mul_of_nonneg_left (by unfold T.sVal T.hVal T.εVal; eprice []) Calendar.dw_nonneg)

theorem stamp620 : Price β (Calendar.scale ^ s 620) := by
  have e := season.nat (s 620)
  rw [← e]
  exact (Calendar.read_power _).2.exactPrice.price.mono
    (mul_le_mul_of_nonneg_left (by unfold T.sVal T.hVal T.εVal; eprice []) Calendar.dw_nonneg)

section
variable [AlmanacTables] [Aperture] [Vista] [Bell]

theorem early {a : Stagebill} {p : Province}
    (ha : a.OK p) (h : Wallet.Birth p a.b) :
    0 < β ∧ (s 365 : ℝ) ≤ β := by
  have i : Calendar.Run a.i := Calendar.run (by have := ha.index; omega)
  have y := Calendar.yr_age i
  rw [← ha.edition.slip, h.age] at y
  rw [Calendar.dw_early (Calendar.yr_early i.next (by rw [y]; decide)), one_mul]
  exact ⟨compare_s.1, compare_s.2.1⟩

theorem opening {p : Province} {e : Ensemble} (he : e.OK p) (q : e.coupon.Fresh) :
    Wallet.Birth p e.y.b where
  age := q.age
  nom v := congrArg Ledger.nom (q.fixed v)
  graze v := (congrArg Ledger.graze (q.fixed v)).trans q.blank
  venue x hx := by
    rw [← he.y.hall] at hx
    exact (q.venue x hx).trans (congrFun (congrArg _ he.y.card) x)

omit [Block] [Desk] [Calendar] [AlmanacTables] [Aperture] [Vista] [Bell] in
theorem venue {p : Province} {b} (h : Wallet.Birth p b) (v X) (hx : 1 ≤ |X 3|) :
    b.nom v X = p.venue X := by
  rw [h.nom]; exact h.venue _ (.inr hx)

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook]

/-- The polar stationarity in a birth year.
No metric agreement with the venue is needed on the whole annulus. -/
structure Still (b : Brochure) : Prop where
  fixed (v) : b.ledger v = b.ledger 0
  time (v t : K) (X : KV 4) : 2 ≤ |X 3| →
    b.nom v (X + ![t, 0, 0, 0]) = b.nom v X
  hol (v : K) (X : KV 4) : 2 ≤ |X 3| →
    Hol (Function.uncurry b.nom) (disc 0 (v, X))

theorem still {p : Province} (m : p.Pantry) {b} (h : Wallet.Birth p b) :
    Still b := by
  have nom {X : KV 4} (v) (hx : 1 ≤ |X 3|) : b.nom v X = p.venue X := by
    exact venue h v X hx
  constructor
  · intro v
    exact congrArg₂ Ledger.mk (h.nom v) ((h.graze v).trans (h.graze 0).symm)
  · intro v t X hx
    rw [show X + ![t, 0, 0, 0] = AxK.shiftT t X by
      exact ext4 rfl (add_zero _) (add_zero _) (add_zero _)]
    have lo : 1 ≤ |X 3| := by brace [hx]
    rw [nom v (show 1 ≤ |(AxK.shiftT t X) 3| from lo), nom v lo, (m.toric X).time t]
  · intro v X hx
    have low : Low 0 (|AxK.srad X - season.rad| + |X 3|) :=
      low_of_one ((by brace [hx] : 1 ≤ |X 3|).trans (le_add_of_nonneg_left (abs_nonneg _)))
    have k := m.view.choose_spec.range.crisp 0 le_rfl spin_nonneg low
    refine (k.comp Hol.id.snd (fun _ (hu : _ ∈ disc 0 (v, X)) => (mem_disc.mp hu).snd)).congr fun z hz =>
      (nom z.1 ?_).symm
    have e := ((mem_disc.mp hz).snd.apply 3).abs_lt (by zprice [] : Low 0 (1:K))
    rw [abs_one] at e
    have f := (abs_abs_sub_abs_le_abs_sub (z.2 3) (X 3)).trans_lt e
    linarith only [(abs_lt.mp f).1, hx]

end

/-! ## Pace alternative

In a sweep testing a wall–pole pair, either the angular
motion may be paid out of spin precision, or we are in
a fresh year testing the alignment gauge itself. -/

open Room Room.Zones

theorem panel_rate (y z : Slip) (j : Panel) : β ≤ Panel.rate Calendar.dw y z j := by
  have h : β ≤ Wage.wide Calendar.dw :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) Calendar.dw_nonneg
  have h' : β ≤ Wage.floorT Calendar.dw :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) Calendar.dw_nonneg
  cases j with
  | wide => exact h
  | upper => exact h.trans (le_max_left ..)
  | lower =>
    dsimp only [Panel.rate, Wage.lower]
    split
    · exact h'
    · exact h'.trans (le_max_left ..)

def Fast (b : Brochure) (X Y : KV 4) :=
  High β (Y-X) ∧ High β (b.hall.R Y - b.hall.R X)

section
variable [Grain] [Peaks] [Loom] [Facia] [Keel]

theorem probes (e : Ensemble) (j : VenueLane) (k : j.chooses Role.pole.rank)
    {μ z} (pay : j.paid e.coupon μ z) {u} (h : u ∈ j.probes e.coupon μ z) :
    (∀ t ∈ delta, Fast e.y.b (u 0).2 (u t).2) ∨
    (e.coupon.Fresh ∧ u ∈ (Keel.pier e.y.b).lines.probes) := by
  cases j with
  | cap | opening | floor => contradiction
  | porch => exact .inr ⟨pay, h⟩
  | face j a =>
    have ne : j ≠ .wide := by rintro rfl; contradiction
    rcases h with h|h
    · refine .inl fun t ht => ?_
      have r := panel_rate e.y.b.slip e.z.b.slip j
      have p := (h.2.2 t ht).1
      refine ⟨(p.1.mono r).snd, ?_⟩
      rw [Hall.R, Hall.R, ← sub_div, sub_sub_sub_cancel_right]
      exact p.2.mono r
    · exact (ne h.2.1.2.1).elim

end

/-! ## Charges -/

variable [AlmanacTables] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

variable {p : Province} {y : Stagebill}

section
variable [Cash]

theorem pay {a : Take} {t}
    (hp : p.OK) (hs : y.OK p) (h : a.role = .pole) (ha : a.Pays y t) (b : Take) :
    2*β ≤ (a.costume t).h + (b.costume t).h := by
  suffices n : β ≤ t.charge / 10 ^ 51 by
    rw [two_mul]; exact add_le_add n n
  rcases ha.fees with r|⟨_, f, _⟩
  · have j := r.charge
    rw [ha.eq] at j
    have k := (Cash.audit hp hs).capital.tailored
    have hx : 0 < y.b.slip.x :=
      (mul_pos k.old_pos Calendar.margin_pos).trans k.old_mul
    have l : β ≤ Calendar.dw * (s 650) :=
      mul_le_mul_of_nonneg_left compare_s.2.2 Calendar.dw_nonneg
    rw [le_div_iff₀ (by norm_num)]
    apply le_trans _ j
    rw [mul_comm]
    apply mul_le_mul (by norm_num) _ spin_nonneg (by norm_num)
    exact (((l.trans (le_add_of_nonneg_right hs.nonneg)).trans
      (le_add_of_nonneg_right k.finer_pos.le)).trans (le_add_of_nonneg_right (by positivity)))
  · rw [h] at f; contradiction

end

/-! ## Closeness of metrics -/

open ZoomCalc.Cart
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]

omit [PiecerAll] [Rider] in
theorem close [GenericTheory] {z}
    (hp : p.Depot) (hy : y.OK p) (hz : Stagebill.OK z p) (v) {X} (hx : X ∈ Geod.Round.band) :
    size (y.b.nom v X - z.b.nom v X) ≤ 1e-20 * (1e-11 * p.hall.s)^2 := by
  have n := hp.jet hy.taut hz.taut v v X hx 0 (by decide) 0 (by rw [size_zero]; exact zero_le_one)
  rw [iterZ_zero] at n
  apply n.trans
  rw [← hp.pow_d, hp.s_eq]
  change _ ≤ 1e-20 * (1e-11 * season.pow T.sVal)^2
  rw [mul_pow, season.pow_nat, ← mul_assoc]
  rw [← inv_mul_le_iff₀ (by brace)]
  exact season.absorb (by rw [← hp.d_eq]; brace [hp.d_small]) (by unfold T.sVal T.hVal T.εVal; eprice [])

omit [PiecerAll] [Rider] in
theorem tuned [GenericTheory] {z} (hp : p.Depot) (hy : y.OK p) (hz : Stagebill.OK z p)
    {B : Bay K} {x} (hb : B.s = p.hall.s) (h : Wedge.Roost B x spin) (v) :
    Tuned B x (y.b.nom v (B.cart gloss x)) (z.b.nom v (B.cart gloss x)) := by
  have m : B.cart gloss x ∈ Geod.Round.band := by
    change |AxK.srad _ - 3| ≤ 0.01
    rw [← radius_srad, B.radius_cart x h.pos.le]
    brace [h.range]
  have j : B.s ≤ 1e-12 := by brace h.temper.small_e h.temper.small_s
  have frame {a} (k : Stagebill.OK a p) :
      Heng.Frame B.s (B.cart gloss x) (a.b.nom v (B.cart gloss x)) := by
    rw [hb]
    exact Heng.of_slate (hb ▸ j) m (k.taut.symm ..)
      ((hp.service (hp.round k.taut v)).slate _ m)
  exact ⟨frame hy, frame hz, by rw [hb]; exact close hp hy hz v m⟩

end

section

open Ultra ZoomCalc Stage Silo Room ZoomCalc.Cart ZoomCalc.BigZ DSL Wedge

variable [Request] [Design] [Forecast] [Block]
variable [Zoom] [Desk] [Calendar] [PiecerAll] [Grain] [Intake] [Yard]

/-! ## A single call -/

structure Day (h : Hall K) (y : Brochure) : Prop where
  hall : y.hall = h
  scale_d : y.hall.d = Calendar.scale
  tailored : y.slip.Tailored
  board (b) : ∃ w, OnBoard y b spin w
  paint : OnDeck y
  colors : (Piecer.piece .pole).colors = {color}
  trench (b) : Supplied y b
  run (a : Take) : a.plays → a.b = y → ∃ t, a.Solo t

def fan (y : Brochure) (b v) := (kit y b v).fan

def gauge (y : Brochure) : Gauge where
  F b := fan y b 0
  C b := supply y b 0

structure Play (y : Brochure) (a : Take) : Prop where
  plays : a.plays
  book : a.b = y

variable {h : Hall K} {y z : Brochure} {t : Take}

namespace Day
variable (d : Day h y)
include d

theorem unpack (b v) : Unpacked y b v spin (d.board b).choose (kit y b v) :=
  (d.board b).choose_spec.pack v

theorem bay (b v) : (fan y b v).bay = cape h b :=
  (d.unpack b v).bay.trans (by rw [d.hall])

theorem chamber (b v) : Chamber (fan y b v) := (d.unpack b v).chamber

theorem temper (b v) : Lode.Temper (fan y b v).bay spin := (d.unpack b v).temper

theorem temperCape (b) : Lode.Temper (cape h b) spin :=
  d.bay b 0 ▸ d.temper b 0

theorem wall (b v) : (supply y b v).Good (cape h b) :=
  d.hall ▸ (d.trench b).good v

theorem seam (b) : Seam ((gauge y).F b) ((gauge y).C b) where
  toChamber := d.chamber b 0
  wall := (d.bay b 0).symm ▸ d.wall b 0

theorem groom (k : Play y t) (b v) : ∃ r, (t.half b v).Groom r :=
  ⟨_, ((d.run t k.plays k.book).choose_spec.fit.broad b).groom v⟩

theorem metric (k : Play y t) (b v) : (t.half b v).shot.g = y.nom v :=
  ((d.run t k.plays k.book).choose_spec.fit.metric b v).trans
    (show t.b.nom v = _ by rw [k.book])

theorem deck (k : Play y t) (r : t.role = .pole) (b v) :
    t.half b v = (deckOf y v).half t.crop b := by
  have p := k.plays
  rw [Take.plays, r, d.colors, Finset.mem_singleton] at p
  rw [Take.half, r, k.book, p]
  rfl

theorem painted (k : Play y t) (r : t.role = .pole) (b v) :
    (kit y b v).Painted (t.half b v) :=
  (d.deck k r b v).symm ▸ d.paint.painted v b t.crop

theorem edge {b v c} (hd : (kit y b v).deep 42 c) : |c 1| ≤ 0.5 := by
  have n : 0 < (kit y b v).year.width.narrow := by
    rw [(d.unpack b v).year]; exact d.tailored.stamps.narrow.pos
  have p : 0 < (kit y b v).year.width.pole := by
    rw [(d.unpack b v).year]; exact d.tailored.stamps.pole.pos
  have hh : 0 < (kit y b v).fan.bay.h := mul_pos (d.temper b v).e (d.temper b v).p
  have hp := (mul_pos (by brace) n).trans_le hd.1
  have hq := (mul_pos (by brace) p).trans_le hd.2
  exact abs_le.mpr
    ⟨neg_le_iff_add_nonneg'.mpr (pos_of_mul_pos_right hq hh.le).le,
     sub_nonneg.mp (pos_of_mul_pos_right hp hh.le).le⟩

end Day

/-! ## Buffer boxes -/

structure Box (x : V4 K) : Prop where
  radial : |x 1| ≤ 0.51
  angle : a x ≤ 0.67

section
omit [Request] [Design] [Forecast] [Block] [Desk] [Calendar] [PiecerAll] [Grain] [Intake] [Yard]
theorem Box.quay {x} (h : Box x) : x ∈ Pole.quay :=
  ⟨h.radial.trans (by brace), h.angle.trans (by brace)⟩

variable {F : Fan K} {x c : V4 K}
theorem box_of_label (h : Chamber F)
    (hr : |c 1| ≤ 0.5) (hs : Kit.reach c ≤ 0.665^2) :
    c ∈ cabin ∧ Box (F.Z c) := by
  unfold Kit.reach at hs
  have hc := to_cabin (c:=c) (by unfold coach; brace [hr, hs])
  have p := h.err hc
  have q : |F.Z c 1 - c 1| ≤ 1/10^18 :=
    ((Sizes.size_vec_le ..).mp p).2 1
  rw [← a_line] at hs
  exact ⟨hc, by brace [q, hr], by brace [hs, p, a_lip (F.Z c) (line c)]⟩

theorem decode_quay [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
    (h : Chamber F) (hx : x ∈ quay) :
    F.decode x ∈ berth := by
  have hc : x ∈ hold := ⟨hx.1.trans (by brace), hx.2.trans (by brace)⟩
  have p := h.err (h.mem hc)
  rw [h.right hc] at p
  have q : |x 1 - F.decode x 1| ≤ 1/10^18 :=
    ((Sizes.size_vec_le ..).mp p).2 1
  have k : Kit.reach (F.decode x) ≤ 1 := by
    rw [Kit.reach, ← a_line]
    brace [p, hx.2, a_lip x (line (F.decode x)), show 0 ≤ a x from norm_nn _]
  unfold Kit.reach at k
  exact ⟨by brace [q, hx.1], by brace [k], by brace [k]⟩

end

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

namespace Day
variable (d : Day h y)
include d

omit [ElemTheory] [GenericTheory] [IntegrationTheory] in
/-- At every light or mark in the polar pen, one is well inside
the scaled cap. -/
theorem badge [Geod.ShootAPI] [Geod.LensTheory] {u b v}
    (k : Play y t) (r : t.role = .pole) (hu : Live (t.half b v) u) :
    let F := fan y b v
    let x := F.bay.cap gloss ((t.half b v).win.pos u)
    Box x ∧ Badge F spin (t.half b v) u x := by
  intro F x
  let c := F.bay.normCoord gloss u
  have pos := d.temper b v
  have chamber := d.chamber b v
  have eq : (kit y b v).coord c = u := pos.param_normCoord u
  have paint := d.painted k r b v
  have a := paint.atCoord c
  rw [eq] at a
  obtain ⟨deep, _, reach⟩ := a.edge (hu.imp_right fun j => .inr (.inr j))
  obtain ⟨mem, box⟩ := box_of_label chamber (d.edge deep) reach
  have g := cue (d.groom k b v).choose_spec hu
  have j : (t.half b v).guide = F.guide := paint.guide
  have e : (fan y b v).Z c = x :=
    congrArg (F.bay.cap gloss) ((congrArg F.guide.Z eq).trans (by rw [g.pos, j]))
  rw [e] at box
  refine ⟨box, g, pos, chamber, j, congrArg _ paint.fringe, mem, ?_, rfl, box.quay⟩
  rw [Kit.coord] at eq
  exact ⟨_, eq ▸ (d.unpack b v).fires mem⟩

end Day

/-! ## Fare propagation -/

/-- Port measured at scaled coordinates x, on chosen side b. -/
structure Stop (h : Hall K) (b : Bool) (X x : V4 K) : Prop extends Port x where
  side : Angle.side X = b
  cap : (cape h b).cap gloss X = x
  here : X = (cape h b).cart gloss x
  lower : 0.23 ≤ a x
  narrow : |x 1| ≤ 0.51

abbrev scale (h : Hall K) (b : Bool) := (cape h b).cap gloss

/-- Fare meter for a pair of brochures, cap and wall copy. -/
def meter (h : Hall K) (y z : Brochure) (b m : Bool) : Meter where
  here := {x | Stop h b x.2 (scale h b x.2)}
  U x := (fan y b x.1).aim (scale h b x.2)
  V x := (supply z b x.1).H m (scale h b x.2)

namespace Day
variable (d : Day h y)
include d
variable {x x' : V4 K}

theorem price_aim (b v v') (hx : Port x) (hx' : Port x') (p : Price spin (x'-x)) :
    Price spin ((fan y b v').aim x' - (fan y b v).aim x) := by
  have h₁ := d.chamber b v
  have h₂ := d.chamber b v'
  let c := (fan y b v).decode x
  have q := (d.board b).choose_spec.drift v v' (decode_quay h₁ hx.quay)
  have k : Price spin ((fan y b v').track c - (fan y b v).track c) := by
    refine price_size.mp (Price.of_le ?_ (size_nonneg _) q)
    rw [d.scale_d]
    have l := stamp610.mul (show Price 0 (min 1 |v'-v|) from
      Price.one.of_le (by positivity) (min_le_left ..))
    rwa [add_zero] at l
  exact Wedge.price_aim h₁ h₂
    (deck_hold hx.overlap.1) (deck_hold hx'.overlap.1) p k.1 k.2.1

theorem price_wall (b v v' m) (hx : Port x) (hx' : Port x') (p : Price spin (x'-x)) :
    Price spin ((supply y b v').H m x' - (supply y b v).H m x) := by
  have q := (d.trench b).lips (v:=v') (w:=v) m hx.overlap.2
  have k : Price spin (fields y b m (v', x) - fields y b m (v, x)) := by
    refine price_size.mp (Price.of_le ?_ (size_nonneg _) q)
    rw [d.scale_d]
    have l := stamp620.mul (show Price 0 (min 1 |v'-v|) from
      Price.one.of_le (by positivity) (min_le_left ..))
    rwa [add_zero] at l
  refine Price.sub_trans (b:=(supply y b v').H m x) ?_ k.2.2
  exact price_by p (by zprice [])
    ((d.wall b v').h_lip m _ (shelf_bank hx'.shelf) _ (shelf_bank hx.shelf))

variable {b m : Bool} {u v : Pin}

theorem same_price (e : Day h z)
    (hu : u ∈ (meter h y z b m).here) (hv : v ∈ (meter h y z b m).here)
    (p : Price spin (scale h b v.2 - scale h b u.2)) :
    (meter h y z b m).same spin u v := by
  change Stop .. at hu hv
  exact same_of_slow (d.price_aim b _ _ hu.toPort hv.toPort p)
    (e.price_wall b _ _ m hu.toPort hv.toPort p)

open Room.Polaris

/-- Here the two snapshots are in fact in a single stationary
brochure. Relative angle gauge controls the meter. -/
theorem same_line {P : Pier} (gs : P.lines.dot = (gauge y).dot)
    (gz : P.lines.z = (gauge y).z) (sp : P.s = h.s)
    (fixed : ∀ t, y.ledger t = y.ledger 0)
    (hu : u ∈ (meter h y y b m).here) (hv : v ∈ (meter h y y b m).here)
    (p : High 0 (scale h b v.2 - scale h b u.2))
    (active : u.2 ∈ P.lines.active) (near : P.lines.near u v) :
    (meter h y y b m).same spin u v := by
  change Stop .. at hu hv
  have a := d.seam b
  have eq : (gauge y).cap b = scale h b := by
    change (fan y b 0).bay.cap _ = _
    rw [d.bay]
  let U := (fan y b 0).aim
  let V := (supply y b 0).H m
  have rose {x} (hx : Port x) : Rose (U x) (V x) :=
    ⟨a.aim_unit (deck_hold hx.overlap.1), (a.wall.point m x hx.overlap.2).unit⟩
  have l := near.2 active m
  simp only [gs, gz, Gauge.dot, Gauge.z, hu.side, hv.side, eq] at l
  have t : Lode.Temper (cape h b) spin := d.temperCape b
  rw [show P.lines.frame.σ = (cape h b).s from sp] at l
  have gap (w : Pin) :
      (meter h y y b m).gap w = U (scale h b w.2) - V (scale h b w.2) := by
    dsimp only [Meter.gap, meter, U, V, fan, kit, supply]
    rw [fixed w.1]
  unfold Meter.same
  rw [gap, gap]
  apply (rose hu.toPort).same_of_line (rose hv.toPort) t.s t.cost _ l
  exact high_by p (by zprice []) (a.cos_lip m _ hv.shelf _ hu.shelf)

end Day

def HarmonyAt (h : Hall K) (y z : Brochure) :=
  ∀ (B : Bay K), B.s = h.s → ∀ x, Roost B x spin → ∀ v,
    Tuned B x (y.nom v (B.cart gloss x)) (z.nom v (B.cart gloss x))

variable [Geod.ShootAPI] [Geod.LensTheory]

/-- Clearance test at actual meetings, using `Sounds`. -/
theorem meeting {t t' : Take} (d : Day h y) (e : Day h z) (tune : HarmonyAt h y z)
    (k : Play y t) (r : t.role = .pole) (k' : Play z t') {b i m : Bool}
    {u : Pin} (echo : Sounds (cape h b) (supply z b u.1) m (t'.half i u.1) t'.short)
    {l l'} (c : Meter.Contact (t.half b) t.short u l)
    (c' : Meter.Contact (t'.half i) t'.short u l') :
    let q := meter h y z b m
    u ∈ q.here ∧ Song spin (q.U u) (q.V u) (t.half b u.1) (t'.half i u.1) l l' := by
  let F := fan y b u.1
  have bay : F.bay = cape h b := d.bay b _
  let x := scale h b u.2
  obtain ⟨box, badge⟩ :
      Box x ∧ Badge F spin (t.half b u.1) l x := by
    unfold x scale; rw [← bay, ← c.1]
    exact d.badge k r (c.2.imp positive (fun h => ⟨_, positive h⟩))
  have cart : u.2 = F.bay.cart gloss x := c.1.symm.trans badge.cart
  rw [← bay] at echo
  obtain ⟨lo, w, tst⟩ := echo.angle (c'.2.imp positive positive)
    badge.quay (c'.1.trans cart)
  have port : Port x := ⟨badge.quay.1, (le_trans (by brace) lo),
    badge.quay.2⟩
  constructor
  · refine ⟨port, ?_, rfl, by rw [← bay]; exact cart, lo, box.radial⟩
    rw [← c.1, badge.follows.side, bay]; rfl
  · refine song badge
      (cue (e.groom k' i u.1).choose_spec (c'.2.imp positive (fun j => ⟨_, positive j⟩)))
      ((e.wall b u.1).point m x port.overlap.2).unit w tst ?_
    rw [metric, metric, c.1, c'.1, d.metric k, e.metric k']
    change Tuned _ x _ _
    rw [cart]
    exact tune F.bay (by rw [bay];rfl) x badge.roost u.1

/-- Tickets in either order. -/
theorem concert {t t' : Take} (d : Day h y) (e : Day h z)
    (tune : HarmonyAt h y z)
    (sounds : HarborSounds z)
    (k : Play y t) (r : t.role = .pole) (k' : Play z t') (r' : t'.role = .wall)
    {τ} (pay : 2*spin ≤ (t.costume τ).h + (t'.costume τ).h)
    {test : Meter → Prop} (ok : ∀ b m, test (meter h y z b m)) :
    Concert spin t t' τ test where
  pay := ⟨spin_nonneg, pay⟩
  tickets b i := by
    obtain ⟨m, w⟩ := sounds t' k'.plays r' k'.book i
    rw [e.hall] at w
    refine ⟨meter h y z b m, ?_, ?_, ok b m⟩
    · intro u l l' c c'
      obtain ⟨p, s⟩ := meeting d e tune k r k' (w b _) c c'
      exact ⟨p, s.ring, s.chime⟩
    · intro u l' l c' c
      obtain ⟨p, s⟩ := meeting d e tune k r k' (w b _) c c'
      exact ⟨p, s.ring', s.chime'⟩

end

section
open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

variable {p : Province} {y : Stagebill}

omit [Aperture] [Vista] [Rider] in
theorem basePay (hy : Audit y) {t} (h : Play y.b t) :
    t.Pays y (Toll.base y.b.slip.year) :=
  ⟨h.plays, h.book, .inl (by rw [h.book]; exact hy.base ..)⟩

variable [Grain] [Intake] [Yard] [Cellar] [Paint] [Cash] [Unary] [Wall.TrenchLease]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [Province.Trust]

theorem day (hp : p.OK) (hy : y.OK p) :
    Day p.hall y.b where
  hall := hy.hall
  scale_d := hy.hall.symm ▸ hp.depot.d_eq
  tailored := (Cash.audit hp hy).capital.tailored
  board b := ⟨_, Cellar.board hp hy b⟩
  paint := Paint.single hp hy
  colors := Paint.colors
  trench := Wall.TrenchLease.supply hp hy
  run t k e :=
    ⟨_, (Unary.score t.role).live hp hy rfl (basePay (Cash.audit hp hy) ⟨k, e⟩)⟩

variable [Peaks] [Zinc.Iron] [Wall.TrenchDeed]
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [Geod.ShootAPI] [Geod.LensTheory]

def LaidOut (p : Province) (g : Ensemble) (q : Meter) :=
  ∃ i j b m, q = meter p.hall (g.day i).b (g.day j).b b m

theorem schedule {g : Ensemble} (hp : p.OK) (hg : g.OK p) {i j} {a b : Take} {τ}
    (h : EitherRole (Take.role a) b.role .wall .pole)
    (k : a.Pays (g.day i) τ) (l : b.Pays (g.day j) τ) :
    Concert spin a b τ (LaidOut p g) := by
  have play {a b : Take} {i j} (r : a.role = .pole) (s : b.role = .wall)
      (k : a.Pays (g.day i) τ) (l : b.Pays (g.day j) τ) :
      Concert spin a b τ (LaidOut p g) :=
    concert (day hp (hg.day i)) (day hp (hg.day j))
      (fun _ e _ hx => tuned hp.depot (hg.day i) (hg.day j) e hx)
      (Wall.TrenchDeed.sounds hp (hg.day j))
      ⟨k.plays, k.eq⟩ r ⟨l.plays, l.eq⟩ s (pay hp (hg.day i) r k b)
      (fun _ _ => ⟨_, _, _, _, rfl⟩)
  exact h.elim (fun e => (play e.2 e.1 l k).swap) (fun e => play e.1 e.2 k l)

theorem mixed : Role.Mixed .wall .pole :=
  fun _ _ hp hg _ _ _ _ _ _ h k l => (schedule hp hg h k l).duet h

end

section
open ZoomCalc Stage Silo

/-! ## Assembly of the heading gauge and mixed pairs -/

section
variable [Request] [Design] [Forecast] [Intake] [Yard]

class Sketch [Survey] : Prop where
  dot [Zoom] (y) : Survey.dot y = (gauge y).dot
  z [Zoom] (y) : Survey.z y = (gauge y).z

@[instance_reducible] def survey : Survey where
  dot y := (gauge y).dot
  z y := (gauge y).z

attribute [local instance] survey

theorem sketch : Sketch := ⟨fun _ => rfl, fun _ => rfl⟩

end

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
variable [Grain] [Intake] [Yard] [Cellar] [Paint] [Cash] [Unary] [Wall.TrenchLease]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [Province.Trust]
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [Geod.Theory] [Geod.LensTheory]
variable [Peaks] [Zinc.Iron] [Wall.TrenchDeed]

theorem mixedTheory : Mixed := ⟨fun hp => mixed hp⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Pole.Angle.survey
  SmoothBranching.ADS.Ext.Relay.Pole.Angle.sketch
  SmoothBranching.ADS.Ext.Relay.Pole.Angle.mixedTheory

end

/-!
# Through the opening

Use the angles and prices at opening calls.

* Isolate coordinate estimates needed here (`Shore`, `Atlas`).
* The plate width input (`Broadside`): near a pole,
  decoded labels enjoy full holomorphic estimates.
* Active lines for alignment and vein secancy.
* Polar chart for the stationary moment steering.
* Also here: mixed meter along probes (only one case of
  the probes needs an opening).

These are uses of the alignment and prediction analysis of ADS
`rgeo`, `rell`.
-/

section

open Ultra ZoomCalc Stage Silo Room Room.Polaris ZoomCalc.BigZ

/-! ## Coordinate inputs -/

variable [Request] [Design] [Forecast] [Block]
variable [Zoom] [Grain]

/-- Working at scaled coordinates. -/
structure Shore (h : Hall K) (b : Bool) (X : V4 K) : Prop where
  quay : scale h b X ∈ quay
  north : 2 ≤ (cape h b).orient X 3
  hol : Hol (scale h b) (disc 0 X)
  high {u Y} : 0 ≤ u → High u (Y-X) → High u (h.R Y - h.R X) →
    High u (scale h b Y - scale h b X)
  cost {v : V4 K} : Price 0 v → Price 0 ((AxK.dr X ⬝ᵥ v) / h.s) →
    Price 0 (difZ (scale h b) X v)
  outward : Hook (difZ (scale h b) X (h.s • AxK.dr X))

variable [Survey] [PiecerAll]

local notation "P" => Wallet.pier

/-- The regions where one can use the cap analysis. -/
structure Atlas (y : Brochure) : Prop where
  points {b X} : Stop y.hall b X (scale y.hall b X) → Shore y.hall b X
  region : (P y).slab ⊆ (P y).lines.region
  active (X) : X ∈ (P y).slab →
    (X ∈ (P y).lines.active ↔ LEstd (0.225 * (P y).p) (u X))
  lit {b X} : X ∈ (P y).lines.region → Stop y.hall b X (scale y.hall b X) →
    X ∈ (P y).lines.active
  overlap {X} : X ∈ (P y).lines.active →
    Shore y.hall (side X) X ∧ Port (scale y.hall (side X) X)
  cap {b X} : X ∈ Pairs.cap (P y) b →
    Shore y.hall b X ∧ |scale y.hall b X 1| ≤ 0.185 ∧ a (scale y.hall b X) ≤ 0.6605

/-! ## Water applied to decoding -/

variable [Desk] [Calendar] [Intake] [Yard] {y : Brochure}

def Broadside (y : Brochure) :=
  ∀ b c, c ∈ berth → Hol (fan y b 0).Z (disc 0 c)

/-- Everything we add in an opening. -/
structure Portico (y : Brochure) : Prop extends Day y.hall y, Atlas y where
  wet : Broadside y
  still : Still y

namespace Portico
variable (d : Portico y)
include d

theorem coords (b v) : (fan y b v).bay.cap gloss = scale y.hall b := by
  rw [d.bay]

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable {X : V4 K} {b : Bool}

theorem wet_decode (h : Shore y.hall b X) {w} (hw : 0 ≤ w) :
    Hol (stop (fan y b 0)) ((P y).box w X) := by
  have deckX : scale y.hall b X ∈ deck :=
    ⟨h.quay.1.trans (by brace), h.quay.2.trans (by brace)⟩
  have c := d.chamber b 0
  have wet := d.wet b _ (decode_quay c h.quay)
  intro u a k
  have close t (ht : t ∈ delta) :=
    (h.high hw (k ht).1 (k ht).2).mono (by exact hw)
  simp only [stop, d.coords]
  exact Chamber.arc_decode (fun _ => _) (fun _ _ => c)
    (fun _ ht => deck_disc deckX (close _ ht))
    (c.disc_decode (deck_hold deckX))
    (fun _ ht => by rw [c.right (deck_hold deckX)]; exact close _ ht)
    (h.hol a (fun _ ht => (k ht).1.mono hw))
    (fun _ a => wet a)

theorem shift (h : Shore y.hall b X) (t) :
    stop (fan y b 0) (AxK.shiftT t X) =
    AxK.shiftT (Polaris.sign b * t) (stop (fan y b 0) X) := by
  simp only [stop, d.coords]
  let dt := Polaris.sign b * t
  have sh (x : V4 K) : x + ![dt, 0, 0, 0] = AxK.shiftT dt x :=
    ext4 rfl (add_zero _) (add_zero _) (add_zero _)
  have pos : scale y.hall b (AxK.shiftT t X) = AxK.shiftT dt (scale y.hall b X) := by
    cases b
    · refine ext4 ?_ rfl rfl rfl
      exact congrArg (X 0 + ·) (one_mul _).symm
    · refine ext4 ?_ rfl rfl rfl
      change -(X 0 + t) = -X 0 + -1*t; ring
  have c := d.chamber b 0
  have x : scale y.hall b X ∈ hold :=
    ⟨h.quay.1.trans (by brace), h.quay.2.trans (by brace)⟩
  have k : inTime (y.nom 0) (y.nom 0) (bitSign b * dt) :=
    d.still.time 0 _
  have z := ((d.board b).choose_spec.echo k).pos (decode_quay c h.quay)
  change (fan y b 0).Z _ = (fan y b 0).Z _ + _ at z
  rw [c.right x, sh, sh] at z
  rw [pos, ← z]
  exact c.left (c.mem x)

/-! ## Alignment station -/

theorem inlet {x} (hx : Port x) (b) : Inlet (fan y b 0) (supply y b 0) x where
  toPort := hx
  seam := d.seam b
  field := d.wet b _ (decode_quay (d.chamber b 0) hx.quay)
  wall i :=
    (((d.trench b).wet le_rfl (d.still.hol 0) i _ hx.overlap.2).comp
      ((Hol.const 0).pair Hol.id) (fun _ => pin_zero)).snd.snd

omit [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] in
theorem gauge_bay (b) : (gauge y).bay b = cape y.hall b := d.bay b 0

theorem bank (hx : X ∈ (P y).lines.active) (e : side X = b) :
    (gauge y).Bank (P y) b X := by
  obtain ⟨shore, port⟩ := d.overlap hx
  rw [e] at shore port
  have cap : (gauge y).cap b = scale y.hall b := d.coords b 0
  constructor
  · rw [cap]; exact d.inlet port b
  · rw [d.gauge_bay]; exact shore.north
  · rw [cap]; exact shore.hol
  · intro w Y hw hy; rw [cap]; exact shore.high hw hy.1 hy.2
  · intro v; rw [cap]; exact shore.cost
  · rw [cap]; exact shore.outward

theorem station [Sketch] : Gauge.Station (gauge y) (P y) where
  z := Sketch.z y
  dot := Sketch.dot y
  south b := by rw [d.gauge_bay]; rfl
  temper b := ⟨_, d.temper b 0⟩
  seam := d.seam
  bank := d.bank
  copy b b' := by rw [d.gauge_bay, d.gauge_bay]; rfl
  radius := ⟨_, pow_pos Grain.pos 30, fun b => by rw [d.gauge_bay, map_pow]; exact le_rfl⟩

theorem line [Sketch] : (P y).LineOK (s 301) :=
  d.station.line (by positivity) d.region d.active

theorem vane [Sketch] : Wax.VeinMark (P y) :=
  d.station.mark rfl

theorem crosses [Sketch] [Geod.ShootAPI] [Geod.LensTheory] (sounds : HarborSounds y)
    {t : Take} (k : Play y t) (r : t.role = .wall ∨ t.role = .pole) (e v l) :
    Wax.VeinCross (P y) (t.half e v) l := by
  have eq : t.half e v = t.half e 0 := by
    rw [Take.half, Take.half, k.book, d.still.fixed v]
  rw [eq]
  have g := gleam (d.groom k e 0).choose_spec
  rcases r with w|p
  · obtain ⟨m, h⟩ := sounds t k.plays w k.book e
    exact d.station.wall (m:=m) (sh:=t.short) g fun b =>
      by rw [d.gauge_bay]; exact h b 0
  · exact d.station.pole (b:=e) g fun u hu =>
      (d.badge k p (.inl (positive hu))).2.follows

end Portico

/-! ## Vega port -/

open Room.Pairs

def polar (y : Brochure) : Take := ⟨.pole, color, .full, false, y⟩

def ship (y : Brochure) : Vega (P y) where
  Q := wind / (P y).ep
  c := Radius.pitch
  pos b u := ((polar y).half b 0).win.pos (unpack u)
  label b := mark (fan y b 0)

/-- The early-year gains and lens compatibility. -/
structure First (y : Brochure) : Prop extends Portico y where
  health (X) : Healthy (y.nom 0 X)
  early : 0 < spin ∧ (s 365 : ℝ) ≤ spin
  solo (b) : ∃ h r, ((polar y).half b 0).shot.Solo h r

theorem Portico.ticket (d : Portico y) : Play y (polar y) :=
  ⟨by change color ∈ (Piecer.piece .pole).colors
      rw [d.colors]; exact Finset.mem_singleton_self _, rfl⟩

namespace First
variable (d : First y)
include d

theorem slack (b) : Slack (fan y b 0).bay.e := by
  rw [d.bay]
  exact Slack.real (Real.sqrt_pos.mpr Grain.pos)

theorem depth (b) {c : V4 K} (hc : |c 1| ≤ 0.19) :
    (kit y b 0).deep 47 c := by
  have t := d.temper b 0
  have p : 0 < (fan y b 0).bay.h := mul_pos t.e t.p
  have n := d.tailored.stamps.narrow.exactPrice.price.high d.tailored.narrow_pos
  have o := d.tailored.stamps.pole.exactPrice.price.high d.tailored.pole_pos
  rw [Kit.deep, (d.unpack b 0).year]
  change 47*y.slip.width.narrow ≤ (fan y b 0).bay.h * _ ∧
    47*y.slip.width.pole ≤ (fan y b 0).bay.h * _
  have l : 0.3 ≤ 0.5 - c 1 := by brace [hc]
  have r : 0.3 ≤ 0.5 + c 1 := by brace [hc]
  exact ⟨by zprice +sign [n, t.coin_h, p, l], by zprice +sign [o, t.coin_h, p, r]⟩

theorem pos (b u) (hu : coach (untag (fan y b 0).bay u)) :
    (ship y).pos b u = (fan y b 0).guide.Z (unpack u) := by
  have j := ((d.painted d.ticket rfl b 0).atCoord _).pos
    (hu.1.trans (by brace)) (hu.2.1.trans (by brace)) (hu.2.2.trans (by brace))
  rw [Kit.coord, untag, fan] at j
  have t := (d.unpack b 0).temper
  rw [t.param_normCoord] at j
  exact j

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem arrives (b) : Arrives (ship y) b (fan y b 0) spin (s 274) (y.nom 0) where
  temper := d.temper b 0
  chamber := d.chamber b 0
  fires h := ⟨_, (d.unpack b 0).fires h⟩
  spin := by rw [d.bay]; rfl
  grain := by rw [d.bay]; rfl
  width := by rw [d.bay]; exact map_mul K.real _ _
  south := by rw [d.bay]; rfl
  Q := rfl
  pitch := rfl
  label := rfl
  layer := (d.unpack b 0).g
  symm X := (d.health X).symm
  det X := (d.health X).det_neg.ne
  pos := d.pos b
  north hx := by rw [d.bay]; exact (d.cap hx).1.north
  box hx := by rw [d.coords]; exact (d.cap hx).2
  high hx h hy := by rw [d.coords]; exact (d.cap hx).1.high h hy.1 hy.2
  wet hx := d.wet_decode (d.cap hx).1 (by positivity)
  shift hx := d.shift (d.cap hx).1

theorem shines {X b} (hx : X ∈ (ship y).win b) :
    ((polar y).half b 0).shine ((ship y).seat b X).1 = 1 ∧
    ((polar y).half b 0).canvas ((ship y).seat b X) = 1 := by
  have train := d.arrives b
  have tight := train.tight hx.1
  have j := ((d.painted d.ticket rfl b 0).atCoord _).fill
    ⟨d.depth b tight.1, (train.narrow hx (d.slack b)).trans (by brace), tight.2⟩
  rw [Vega.seat, train.toTrain.seat]
  exact ⟨j.2.1, j.2.2.1⟩

theorem ready [Lens.Theory] :
    (ship y).Ready ((polar y).stave 0) where
  tiled := rfl
  pos _ _ := rfl
  shine hx := (d.shines hx).1
  canvas hx := (d.shines hx).2
  opt {b _} _ :=
    let ⟨_, _, j⟩ := d.solo b
    optical (d.painted d.ticket rfl b 0).fringe j _

theorem vega [Lens.Theory] [Geod.ShootAPI] [AxK.Theory] [FilterTheory] [TransferTheory]
    [Press] [Head] [Harmony] :
    ∃ (V : Vega (P y)) (i : Year.Color), i.val = 0 ∧
      V.Good (y.nom 0) (s 274) (s 365) ∧
      ⟨9, i⟩ ∈ Press.cells .full ∧
      ∀ v, V.Ready (Wallet.stave y v .full ⟨9, i⟩) := by
  refine ⟨ship y, color, rfl,
    good d.arrives (by positivity) ?_ d.early.1 d.early.2,
    (polar y).in_cells.mpr d.ticket.plays, ?_⟩
  · change 0 ≤ (s 302 : ℝ); positivity
  · intro v
    rw [Wallet.stave, d.still.fixed]
    exact ((polar y).press_stave 0).symm ▸ d.ready

end First
end

/-! ## Region check

Access to active lines requires converting between the different
angles of aperture in use. `Polaris.u` is sine of colatitude;
`Zinc.u` has already been normalized by grain. -/

namespace Atlas
open scoped VBrace

open Ultra ZoomCalc Stage Silo Room Room.Polaris ZoomCalc.Cart ZoomCalc.BigZ
open Zinc (p ep)

variable [Zoom] {X : V4 K}

theorem dr (X : V4 K) : AxK.dr X = Zones.ray X :=
  ext4 (mul_zero _).symm rfl rfl rfl

theorem ray_unit (r : 0 < gloss.radius X) : Zones.ray X ⬝ᵥ Zones.ray X = 1 := by
  rw [Zones.ray, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dot4,
    Fin.cons_zero, zero_mul, zero_add]
  change (AxK.srad X)⁻¹ * ((AxK.srad X)⁻¹ * (X 1 * X 1 + X 2 * X 2 + X 3 * X 3)) = _
  rw [← radius_srad, ← sq, ← sq (X 2), ← sq (X 3), ← Bay.radius_sq]
  field_simp

variable [Grain] {h : Hall K} {b : Bool} {β : ℝ} (c : City h b β)
include c

section
variable [ArcTheory] [ElemTheory] [GenericTheory]

theorem outward (hx : X ∈ (cape h b).cone) :
    Hook (difZ (scale h b) X (h.s • AxK.dr X)) := by
  have un := ray_unit ((Bay.cone_pos hx).trans_le ((cape h b).radius_ge _))
  rw [dr]
  let v := difZ (scale h b) X (h.s • Zones.ray X)
  change Hook v
  have top : v 1 = (cape h b).h⁻¹ := by
    rw [cape_h]
    unfold v scale
    rw [City.cap_one hx, dotProduct_smul, un, smul_eq_mul, mul_one,
        ← div_div, div_self (show h.s ≠ 0 from c.s.ne'), one_div]
  have m := c.dif_cap_leave hx (h.s • Zones.ray X)
  rw [size_smul] at m
  constructor
  · change size v ≤ _
    rw [leave_size, top]
    refine max_le (by rw [two_mul]; exact le_add_of_nonneg_right (abs_nonneg _)) (m.trans ?_)
    have len : size (Zones.ray X) ≤ 1 := by vbrace [un]
    change 5 / (cape h b).p * (|(cape h b).s| * size (Zones.ray X)) ≤ _
    unfold Bay.h
    brace [len, c.ee] c.small_e c.small_s
  · rw [top]; zprice [c.coin_h]

variable [IntegrationTheory]

theorem shore (s : Site h b X) (q : scale h b X ∈ quay) : Shore h b X where
  quay := q
  north := s.north.trans (Sizes.orient (cape h b) X 3).symm.le
  hol := Bay.hol_cap (s.cone c)
  high hu j k := by
    refine c.cap_high (s.nearby c ?_) (s.cone c) j k
    have h := high_size.mpr (j.mono hu)
    zprice +sign [h]
  cost {v} j r := by
    rw [dr] at r
    rw [← price_size, leave_size]
    have k := Price.of_le (by zprice [c.grain, price_size.mpr j] : Price 0 _)
      (size_nonneg _) (c.dif_cap_leave (s.cone c) v)
    unfold scale
    rw [City.cap_one (s.cone c), ← div_div]
    zprice [k, c.ep_coin, r]
  outward := outward c (s.cone c)

end

/-- Working radial window. -/
def Belt (h : Hall K) (X : V4 K) : Prop := |h.R X - 0.116| ≤ 0.7 * ep

theorem thin (hx : Belt h X) : |AxK.srad X - 3| ≤ 0.01 := by
  rw [← radius_srad, ← c.r_cap X]
  have e : |(cape h b).cap gloss X 1| ≤ 0.7 := by
    rw [cape_R, abs_div, abs_of_pos c.ep_pos]; exact (div_le_iff₀ c.ep_pos).mpr hx
  vbrace [e, c.ee] c.small_e c.small_s

theorem pos (hx : Belt h X) : 0 < gloss.radius X := by
  rw [radius_srad]; brace [thin c hx]

theorem latitude (r : 0 < gloss.radius X) : CapStage.lat p X = (Zinc.u X)^2 := by
  rw [CapStage.lat, show AxK.sdir X 2 = Zones.ray X 3 from rfl, ← c.u_sq X r, mul_pow]
  exact mul_div_cancel_left₀ _ (pow_pos c.p_pos _).ne'

theorem sine (r : 0 < gloss.radius X) : u X = p * Zinc.u X := by
  rw [Polaris.u, ← radius_srad]
  have n : 0 ≤ AxK.cylrad X := K.sqrt_nonneg _
  rw [← sq_eq_sq₀ (div_nonneg n r.le) (mul_nonneg c.p_pos.le (c.u_nn X)),
      c.u_sq X r, ray_three, div_pow, div_pow,
      AxK.cylrad, K.sq_sqrt (by positivity)]
  field_simp
  rw [Bay.radius_sq]
  ring

/-! ### Infinitesimal margins -/

local infix:50 " ≤ₛ " => LEstd

omit c [Grain] in
theorem margin {x y e : K} (h : Slack e) (k : x ≤ₛ y) :
    x ≤ 0.0001*e + y := by
  obtain ⟨r, hr, rfl⟩ := h
  apply Slack.upper _ k
  exact ⟨0.0001*r, by positivity, by norm_num [map_ofNat]⟩

omit c in
theorem radial {a : K} (j : |h.R X - 0.116| ≤ₛ a*ep) :
    |h.R X - 0.116| ≤ (0.0001+a)*ep := by
  have s : Slack ep := Slack.real (mul_pos (Real.sqrt_pos.mpr Grain.pos) Grain.pos)
  rw [add_mul]
  exact margin s j

theorem belt {a : K} (j : |h.R X - 0.116| ≤ₛ a*ep) (l : 0.0001+a ≤ 0.7) :
    Belt h X :=
  (radial j).trans (mul_le_mul_of_nonneg_right l c.ep_pos.le)

theorem upper {a : K} (hx : Belt h X) (hi : u X ≤ₛ a*p) :
    Zinc.u X ≤ 0.0001+a := by
  rw [← mul_le_mul_iff_left₀ c.p_pos, add_mul, mul_comm (Zinc.u X),
    ← sine c (pos c hx)]
  exact margin (Slack.real Grain.pos) hi

theorem lower (hx : Belt h X) (lo : 0.225*p ≤ₛ u X) :
    0.224 ≤ Zinc.u X := by
  have m := margin (e:=p) (Slack.real Grain.pos) lo
  rw [sine c (pos c hx)] at m
  rw [← mul_le_mul_iff_right₀ c.p_pos]
  linarith only [m, c.p_pos]

theorem into {r : K} (j : |h.R X - 0.116| ≤ₛ r*ep)
    (l : r ≤ 0.605) (hi : Zinc.u X ≤ 0.6601) (north : 0 ≤ bitSign b * X 3) :
    Site h b X ∧
    |(cape h b).cap gloss X 1| ≤ 0.0001+r ∧ a ((cape h b).cap gloss X) ≤ 0.6605 := by
  obtain ⟨n, k, m⟩ := c.cap_near north (radial j) (by brace [l]) (by brace [hi])
  have hi' : a ((cape h b).cap gloss X) ≤ 0.6605 := by brace [hi, m] c.p_small
  exact ⟨⟨n.trans (Sizes.orient ..).le, by brace [k, l], by brace [hi']⟩, k, hi'⟩

theorem ticket (hx : Stop h b X (scale h b X)) : Site h b X :=
  hx.here.symm ▸ c.quay_site hx.toPort.quay

variable [Request] [Design] [Block]

theorem slab (j : |h.R X - 0.116| ≤ₛ 0.605*ep) (hi : u X ≤ₛ 0.4*p) :
    X ∈ (CapStage.polarAt h.s p).region := by
  have r := belt c j (by brace)
  have u := upper c r hi
  constructor
  · intro s hs
    apply le_trans _ (K.real_strictMono hs).le
    rw [show K.real 0.385 = 0.385 by norm_num [map_ofNat]]
    brace [thin c r]
  · intro s hs
    apply le_trans _ (K.real_strictMono hs).le
    rw [latitude c (pos c r), show K.real (0.625^2) = 0.625^2 by norm_num [map_ofNat]]
    brace [u, c.u_nn X]

theorem active_port
    (j : |h.R X - 0.116| ≤ₛ 0.605*ep)
    (lo : 0.225*p ≤ₛ u X)
    (hx : X ∈ (CapStage.polarAt h.s p).region)
    (north : 0 ≤ bitSign b * X 3) :
    Site h b X ∧ Port (scale h b X) := by
  have r := belt c j (by brace)
  have l := lower c r lo
  have k := hx.2 (0.63^2) (by norm_num)
  rw [latitude c (pos c r), show K.real (0.63^2) = 0.63^2 by norm_num [map_ofNat]] at k
  obtain ⟨s, i, u⟩ := into c j le_rfl (by brace [k]) north
  exact ⟨s, i.trans (by brace),
    show 0.2 ≤ a _ from by brace [l, s.incline c] c.p_small, u.trans (by brace)⟩

omit [Request] [Design] [Block] in
theorem shine (hx : Stop h b X (scale h b X)) :
    0.225*p ≤ₛ u X ∧ |h.R X - 0.116| ≤ₛ 0.605*ep := by
  have s := ticket c hx
  have lo : 0.225 ≤ Zinc.u X := by
    have a : 0.23 ≤ a ((cape h b).cap gloss X) := hx.lower
    brace [a, s.incline c] c.p_small
  constructor
  · rw [sine c (s.pos.trans_le ((cape h b).radius_ge _)), mul_comm p]
    exact leStd (mul_le_mul_of_nonneg_right lo c.p_pos.le)
  · apply leStd
    rw [c.cap_R, add_sub_cancel_left, abs_mul, abs_of_pos c.ep_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (hx.narrow.trans (by brace)) c.ep_pos.le

omit c

variable [Forecast] [PiecerAll] [Survey]
  [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem create {y : Brochure} (city : ∀ b, City y.hall b β) :
    Atlas y where
  points {b _} hx := shore (city b) (ticket (city b) hx) hx.toPort.quay
  region _ hx := slab (city false) hx.1 hx.2
  active _ hx := ⟨fun k => k.2.1, fun j => ⟨slab (city false) hx.1 hx.2, j, hx.1⟩⟩
  lit j hx := ⟨j, shine (city _) hx⟩
  overlap {X} hx := by
    have c := city (side X)
    have north : 0 ≤ bitSign (side X) * X 3 := by
      unfold side bitSign
      by_cases h : X 3 < 0
      · simp [h, h.le]
      · simp [h, not_lt.mp h]
    obtain ⟨s, q⟩ := active_port c hx.2.2 hx.2.1 hx.1 north
    exact ⟨shore c s q.quay, q⟩
  cap {b X} hx := by
    have c := city b
    have j : |y.hall.R X - 0.116| ≤ₛ 0.18*ep := hx.1.1
    have z : u X ≤ₛ 0.66*p := hx.1.2
    have u := upper c (belt c j (by brace)) z
    have north : 0 ≤ bitSign b * X 3 := by
      rw [← show isom b X 3 = bitSign b * X 3 by
        cases b
        · exact (one_mul _).symm
        · exact (neg_one_mul _).symm]
      exact hx.2
    obtain ⟨s, i, a⟩ := into c j (by brace) (u.trans (by brace)) north
    exact ⟨shore c s ⟨i.trans (by brace), a.trans (by brace)⟩, i.trans (by brace), a⟩

end Atlas

open ZoomCalc Stage Silo Room Room.Polaris

/-! ## Prism: through the probes -/

variable [Request] [Design] [Forecast] [Block] [Grain] [Intake] [Yard] [PiecerAll] [Survey]

local notation "P" => Wallet.pier

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

section
variable [Zoom] [Desk] [Calendar] {y : Brochure} {u : K → Pin}

theorem holds_line [Sketch] (d : Day y.hall y) (a : Atlas y)
    (fixed : ∀ t, y.ledger t = y.ledger 0)
    (h : u ∈ (P y).lines.probes) (b m : Bool) :
    (meter y.hall y y b m).holds spin u := by
  intro t ht l r
  have n := h.2.2 t ht
  have e := Gauge.box_pace n.1
  have s : 0 ≤ (P y).lines.frame.T := by change 0 ≤ (s 302 : ℝ); positivity
  exact d.same_line («P» := P y) (Sketch.dot y) (Sketch.z y) rfl fixed l r
    (((a.points l).high s e.1 e.2).mono s) (a.lit h.2.1 l) n

theorem holds_fast {y' z} (d : Day y.hall y') (e : Day y.hall z) (a : Atlas y)
    (h : ∀ t ∈ delta, Fast y (u 0).2 (u t).2) (b m : Bool) :
    (meter y.hall y' z b m).holds spin u := by
  intro t ht l r
  exact d.same_price e l r
    ((a.points l).high spin_nonneg (h t ht).1 (h t ht).2).price

end

variable [Aperture] [Vista] [Bell] [Rider]
variable [Cellar] [Paint] [Cash] [Unary] [Wall.TrenchLease]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [Province.Trust]

theorem atlas [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {y : Stagebill}
    (hp : p.OK) (hy : y.OK p) : Atlas y.b :=
  Atlas.create (fun b => ⟨hy.hall.symm ▸ (day hp hy).temperCape b⟩)

section
variable [Sketch]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar] [Keel] [Wallet.Slipway]
variable [Peaks] [Loom] [Facia]

theorem holds {p : Province} {g : Ensemble} (hp : p.OK) (hg : g.OK p)
    (j : VenueLane) (k : j.chooses Role.pole.rank)
    {μ z} (pay : j.paid g.coupon μ z) {u} (h : u ∈ j.probes g.coupon μ z)
    (q) (l : LaidOut p g q) :
    q.holds spin u := by
  have a := atlas hp hg.y
  obtain ⟨i, t, b, m, rfl⟩ := l
  rw [← hg.y.hall]
  rcases probes g j k pay h with e | ⟨f, e⟩
  · refine holds_fast ?_ ?_ a e b m
    · rw [hg.y.hall]; exact day hp (hg.day i)
    · rw [hg.y.hall]; exact day hp (hg.day t)
  · have v : (!g.pair) = true := by rw [show g.pair = false from f.solo]; rfl
    have hday : ∀ r, g.day r = g.y := fun
      | false => rfl
      | true => (hg.solo v).symm
    rw [Wallet.Slipway.eq] at e
    rw [hday, hday]
    refine holds_line ?_ a f.fixed e b m
    rw [hg.y.hall]; exact day hp hg.y

end

variable [Geod.Theory] [Geod.LensTheory]

theorem prism [Keel] [Wallet.Slipway] [Peaks] [Loom] [Facia] [Zinc.Iron] [Wall.TrenchDeed] :
    Prism where
  sparkle hp hg := by
    intro _ _ _ _ _ r _ _ a b j _ pay ka kb _ _ _ u h
    have k : j.chooses Role.pole.rank := r.elim (fun e => e.2 ▸ kb) (fun e => e.1 ▸ ka)
    exact (schedule hp hg r a.pays b.pays).synced u (holds hp hg j k pay h)

end

/-! ## Closing the port -/

variable [Boiler]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {y : Stagebill}

theorem portico (hp : p.OK) (hy : y.OK p) (h : Wallet.Birth p y.b) :
    Portico y.b where
  toDay := hy.hall.symm ▸ day hp hy
  toAtlas := atlas hp hy
  wet b c hc := by
    change Hol (kit y.b b 0).fan.Z _
    let w := Boiler.venue hp hy (venue h) b 0 c hc
    exact fixed_zero (fun v => (kit y.b b v).fan.Z) ((Boiler.water hp hy b).shower w).pos
  still := still hp.depot.toPantry h

theorem first [Ember] (hp : p.OK) (hy : y.OK p) (h : Wallet.Birth p y.b) :
    First y.b := by
  have d := portico hp hy h
  have pay := basePay (Cash.audit hp hy) d.ticket
  exact { d with
    early := early hy h
    health := (Ember.paid hp hy pay).healthy 0
    solo := fun b => ⟨_, _, ((Ember.dressed hp hy pay).calm 0).shot b⟩ }

end

variable [Geod.Theory] [Geod.LensTheory]
variable [Sketch]

omit [Geod.LensTheory] in
theorem pier [Ember] [Lens.Theory] [AxK.Theory] [FilterTheory] [TransferTheory]
    [Press] [Head] [Harmony] [Deep] :
    Wallet.PolePier where
  depth := Deep.depth
  line hp hy h := (portico hp hy h).line
  vega hp hy h := (first hp hy h).vega

theorem vein [Keel] [Wallet.Slipway] [Peaks] [Zinc.Iron] [Wall.TrenchDeed] :
    Wax.Vein where
  mark hp hg f := by
    rw [Wallet.Slipway.eq]
    exact (portico hp hg.y (opening hg f)).vane
  crosses hp hg f t k b _ := by
    rw [Wallet.Slipway.eq]
    exact (portico hp hg.y (opening hg f)).crosses
      (Wall.TrenchDeed.sounds hp hg.y) ⟨k, b⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Pole.Angle.prism
  SmoothBranching.ADS.Ext.Relay.Pole.Angle.pier
  SmoothBranching.ADS.Ext.Relay.Pole.Angle.vein

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Angle
