module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Loft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse.Registry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.BandExitTint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GlideTrips
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Office
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.DewDye
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Dew.Month
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Sunray.SunTower

/-!
# Sealing the packet toolkit

For F.D8–10. Installation on an office via a small equipment list.
Two final arguments:

* **chime**: a pressure slot firing off-channel
  (the axial off-tone retained projection) cannot be assigned
  its own charge by any hearing rule. We also need this failure
  when a *bill* fires: otherwise we could assemble a gate from
  sufficiently many hearing rules, giving an axial symmetry
  killing the bill. Here we exploit gate stability of the solve,
  including optical outputs.
* **release**: setting off a single new line (seed) on a fresh
  ray produces a primary wave that is payable at the *same key*.
  Here we carry both mint and stamp through release on the rays.
  In particular this gives the primary stamp on the pilot.

At the end we install everything on honest offices for the Kiln Law.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

section

open ZoomCalc Place Aurora
open scoped Classical

open Axis
open scoped ArrayFast
variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
  {m : Menu} {b : Book} {o : Office b} {s : Show o.toJar}

variable {e : Age} {j : ℕ} {σ : Type} [Finite σ]
    {u : Packet b.page} {v : σ → Packet b.page} {I : Finset σ}

open Kiln.Fuse Aurora.Fuse

local notation "day" => e.showing o.toJar
local notation "ret" => Ret.mac none

/-! ## Optical gate tests -/

section

variable [IntegrationTheory] [FourierTheory] [HullTheory]

private theorem screen {g H t} (h : (o.tent s .warm g).Nice (o.rig.furnace t) H) :
    Rigging o g.ok H := by
  intro d q l hq hl ne
  by_contra hn
  exact ne (tint_zero h hq (fun _ hf => by_contra fun n => hn (hf.2.ok hl n)))

variable [VentTheory]

theorem Mesh.carry [ButterflyTheory] {t ok}
    (h : Mesh s t ok) (B : Brazier o s t)
    (hu : Kindling b (o.house s .warm) u)
    (hv : ∀ i, MetB (o.house s .warm) (v i))
    (ku : Routed ok u) (kv : ∀ i ∈ I, Routed ok (v i)) :
    Carried o ok (mold o.rig t u v I) :=
  let g := B.grade h.tile (h.rail B.not_full) hu hv ku.keen (fun i hi => (kv i hi).keen)
  ⟨(keen_of_tent g.y.has).ok, (keen_of_tent g.F).ok,
    (B.wave_buzz h.tile g.y).ok, screen g.H, fun ℓ => screen (g.G ℓ)⟩

theorem Brazier.litRay [BoilerTheory] (B : Brazier o s ret) : LitRay o s := by
  intro g k tile paid z hz hx a t
  have lit : (o.tent s .warm g).Lit (o.rig.furnace ret) .bare :=
    VentTheory.lit B.hot.sound ((B.corner tile).place (by simp) Gate.Rail.mac_none)
  refine tint_congr (θ := 0) (BoilerTheory.ticket lit paid).graded.J
    (fun _ h => B.guarded.ether h a t z (tile.halo hx)) ?_ hz
  intro f hf
  have h : g.axis (a, 0, z.1) := tile.axis.mpr hx
  exact (hf.2.axis .zero h t).trans (by rw [tile.weight_zero h, one_mul])

end

theorem Fuse.Stamp.keen {g : Gate m} {f} (h : Stamp g f) (q : g.quiet = ∅) :
    Keen g f :=
  .make q (fun _ _ => h.ok) (fun _ _ => h.axis)

theorem Keen.stamp {g : Gate m} {f} (h : Keen g f) : Stamp g f :=
  ⟨fun i => h.ok i, h.axis⟩

/-! ## Equipping an office -/

omit [Socket] in
theorem Fuse.Scene.shelter (c : Fuse.Scene o) : Band.Shelter o.a :=
  ⟨c.venue.toFieldOK, c.ready.width, c.ready.regular⟩

omit [Socket] in
theorem Fuse.Scene.halo (c : Fuse.Scene o) (X) (hx : b.Lit X) : Halo b X := by
  intro Y hy
  refine shade_lit c.shelter
    (((c.admission (Age.idle_valid b)).sturdy.small (d := (0,0,X)) (d' := (0,0,Y)) hx ?_).lit.mp hx)
  simp only [Prod.mk_sub_mk, sub_self]
  exact .pair .zero (.pair .zero (hy.high (by linarith only [c.tariff.d])))

structure Wreath (o : Office b) : Prop extends Foundry o where
  guarded : o.Guarded
  venue (i j) : (fun a x => o.oracle.venue a x i j) ∈ (o.oracle.cue .bare).cue
  glaze : Roost.Glaze o
  valve {s : Show o.toJar} : s.Valid → o.Valve s .warm
  licence : Licence o
  wave {s : Show o.toJar} : s.Valid → s.program.stage ≠ .idle →
    ∀ {F}, s.Contract F → (o.house s .warm).Wave (o.seed F)
  scene : Fuse.Scene o
  clasp : Clasp o
  awning : Awning o
  cost : 3*b.f + handle o ≤ b.tiny
  dye {s : Show o.toJar} : s.Valid → Dye o s
  pin {s : Show o.toJar} : s.Valid → Thimble o s

namespace Wreath

variable (w : Wreath o)
include w

theorem cash : Low (b.i 2) b.cashUnit :=
  w.scene.tariff.cash_low.mono (by eprice [w.scene.tariff.f])

theorem shock (hs : s.Valid) {t} (ht : t ≠ .full) : Thermal o s .warm t :=
  w.licence.thermal hs Season.warm_valid ht

theorem burner (hs : s.Valid) (live : s.program.stage ≠ .idle) : Burner o s :=
  ⟨w.toFoundry, hs, w.wave hs live, fun _ => w.shock hs (by simp),
    fun h => w.awning.label hs.sound h⟩

theorem brazier (hs : s.Valid) {t} (ht : t ≠ .full) : Brazier o s t :=
  ⟨w.hot, w.guarded, w.venue, hs, ht, (w.shock hs ht).wild, (w.shock hs ht).paid⟩

theorem buttress (he : e.Valid b) (live : e.stage ≠ .idle) : Buttress o e :=
  ⟨by cases h : e.stage
      · exact (live h).elim
      · exact .inl rfl
      · exact .inr rfl,
    (w.scene.admission he).sturdy,
    fun late _ _ h fresh => w.scene.vault he h ((he.late.mp late).trans_le fresh)⟩

variable [FourierTheory] [IntegrationTheory] [GenericTheory]
  [Wire] [Pane.Factory] [VentTheory] [ButterflyTheory]

theorem bay (he : e.Valid b) (live : e.stage ≠ .idle) : Bay o e := by
  have hs := he.showing w.scene.tariff.f o.toJar
  have braz (d) : Brazier o day (.mac d) := w.brazier hs (by simp)
  have B := w.buttress he live
  exact ⟨(w.burner hs live).landing he B braz, ⟨braz _,w.valve hs,B⟩, w.licence, w.dye hs⟩

theorem retreat (he : e.Valid b) (late : e.stage = .late) : Retreat o e :=
  ⟨w.bay he (by simp [late]), w.clasp.latch he late, w.awning.picks he late⟩

theorem tier (he : Tier b e) : Retreat o e :=
  w.retreat he.valid (he.valid.late.mpr he.pos)

theorem shelf (hj : 0 < j) (hle : j ≤ Rung.steps b.page) : Shelf o j :=
  ⟨w.retreat (Age.wage_valid hj hle _) rfl, w.licence.scales hj hle, w.cost, w.scene.shelter⟩

variable [Axis.Theory] [ClockTheory] [GraftTheory]

theorem bridge [BoilerTheory] (hj : 0 < j) (hle : j ≤ Rung.steps b.page) : Bridge o j :=
  let g := w.shelf hj hle
  g.bridge (w.pin g.valid)

theorem truck [HullTheory] [RawTheory] : Truck o where
  mesh hs ht h _ _ _ _ _ := h.carry (w.brazier hs ht)
  base he live := (w.bay he live).oar
  wall he cut := (w.bay he (by simp [cut])).thatch cut

end Wreath

/-! ## Bill certificate

A witness of incompatible pricing in the fiber over a point
with a nonzero fee charge.
-/

variable [FourierTheory] [IntegrationTheory]
  [VentTheory] [Axis.Theory]

section

variable [HullTheory] [BoilerTheory]

theorem Bay.bill (g : Bay o e) (c : Fuse.Scene o)
    (hu : Oarsman o day u) (hv : ∀ i, Paddle o day (v i))
    {a p} (hp : Walk b p) (n : billow o u v I a p ≠ 0) :
    ∃ d, d.2.2 = b.ann.pocketChart p ∧ Flash o e u v I d 0 := by
  by_cases hear : ∀ d : SeatPoint, d.2.2 = b.ann.pocketChart p → ∃ L, Hearing u v I d L
  · obtain ⟨k,tile,q,hx,ku,kv⟩ := test_gate (o := o) (e := e) c.tariff.d
      (fun _ hy => shade_walk c.shelter hp hy) hear
    have B := g.roost.brazier
    rw [billow_fee g.mac hp] at n
    exact (n (LitRay.vanish g.mac B.litRay B hu hv tile (ku.keen q)
      (fun i hi => (kv i hi).keen q) hp hx a)).elim
  push Not at hear
  obtain ⟨_,r,h⟩ := hear
  exact ⟨_, r, .inl rfl, g.billow_mint hu.kindling (fun i => (hv i).fuel) hp n,
    fun L hear => (h L hear).elim⟩

theorem Retreat.observation [ButterflyTheory]
    (r : Retreat o e) (c : Fuse.Scene o) (glaze : Roost.Glaze o)
    (p : Fuse.Probe o e u v) : Observation o e u v I :=
  let hv := fun i => r.paddle (p.dirs i).rover
  let chime : Chime o e u v I (photo o u v I) :=
    ⟨r.probe p, r.photo_mint p.cap.kindling (fun i => (hv i).fuel),
      fun lit hear _ hl => r.hear p glaze lit hear hl⟩
  ⟨r.probe p, chime.alarm c r.latch, r.bill c p.cap.elder.oarsman hv⟩

end

/-! ## Launching through the release channels -/

section

variable {k : Stem o.a} {f : Spark}

local notation "wake" => foam o e.j u (Pi.single k f)

variable [GraftTheory] [Wire] [ButterflyTheory]

theorem Bay.voucher (g : Bay o e) (c : Fuse.Scene o)
    (B : Brazier o day (.mac (some e.j))) {cold} (base : Base o e u cold)
    (hu : Kindling b (o.hearth e) u) (p : Prompt o e k f) (nc : k.r.node.kind ≠ .cut) :
    Fuse.Voucher o e k wake := by
  obtain ⟨x,tile,q,rail,ku,sig⟩ := signature_gate c g.age c.tariff.d c.halo p.visible
    (fun n => p.head (congrFun n _)) p.fresh nc base
  have h := sig.stamp (g.key_path p) (g.key_shift p)
  exact sig.release c g.age tile p.fresh
    (g.primary_keen p hu B tile rail (ku.keen q) (h.keen q)).stamp
    (g.primary_mint p hu base.has_mint)
    (Cast.admits (g.primary_has p hu))

omit [FourierTheory] [IntegrationTheory] [VentTheory] [Axis.Theory] [GraftTheory]
  [Wire] [ButterflyTheory] in
theorem Fuse.Voucher.issued {z} (h : Fuse.Voucher o e k z)
    (p : Prompt o e k f) (nc : k.r.node.kind ≠ .cut)
    (kind : Routed (fun _ l => channel l.1 ∈ Kin.ret ∨ l = k.word) z) :
    Issued o e (lot k) 0 z := by
  refine ⟨h.tone, ⟨p.fresh, ?_, ?_⟩, nc, fun hl n => ?_⟩
  · intro _ _ eq
    cases eq
    exact p.visible
  · intro _ _ eq
    cases eq
    exact p.head
  · obtain ⟨s, _, r⟩ := h.seats hl n
    exact ⟨k, s, (kind hl n).elim r (fun w => congrArg Prod.fst w), rfl, .inr rfl⟩

variable [ClockTheory] [GenericTheory] [BoilerTheory]

theorem Retreat.spend (r : Retreat o e) (c : Fuse.Scene o)
    (B : Brazier o day (.mac (some e.j))) (he : Tier b e)
    (hu : Captain o e u) (p : Prompt o e k f) :
    Spent o e (lot k) wake := by
  have nc := Fuse.Scene.uncut he.pos p.fresh
  have fresh := (r.sparkback p hu.elder hu.kin).fresh
  have h := r.voucher c B (Fuse.base c r.latch he hu) hu.kindling p nc
  refine ⟨fresh, (r.latch.off_eq_zero fresh.cabin).mpr h.tone, h.issued p nc ?_⟩
  intro d l hl n
  obtain ⟨_,eq,_⟩ := (r.latch.keep_eq fresh.cabin _).mp fresh.kin d l hl n
  exact .inl (.inr ⟨_,eq.symm⟩)

end

/-! ## Stock and pilot -/

variable [HullTheory] [ClockTheory] [GraftTheory] [ButterflyTheory]
  [Wire] [GenericTheory] [Pane.Factory] [BoilerTheory]

namespace Wreath

variable (w : Wreath o)
include w

theorem stock : Stock o :=
  Fuse.stock w.scene w.clasp {
    observation _ he := (w.tier he).observation w.scene w.glaze
    spend he :=
      let g := w.tier he
      g.spend w.scene (w.brazier g.valid (by simp)) he
    license h := Fuse.license w.scene w.cash h (fun _ hf => hf.cost)
  }

theorem raft [RawTheory] (he : e.Valid b) (live : e.stage ≠ .idle) : Raft o e := by
  have g := w.bay he live
  have r := w.retreat he
  refine ⟨?_, fun late => (r late).fresh_skiff, ?_⟩
  · intro _ _ _ _ hv hi
    refine g.afloat r w.glaze hv hi (fun move => g.bill w.scene ⟨g.mac.zero,?_⟩
      (fun i => ⟨g.fuel (hv i),move i⟩))
    intro _ _ _ _ _ _ _ _ _
    simp
  · intro _ _ p star nc
    have base : Base o e 0 True := ⟨PureTone.zero, by simp [seats_zero]⟩
    have h := g.voucher w.scene (w.brazier g.valid (by simp)) base g.launch.zero p nc
    exact ⟨h.issued p nc (fun _ _ hl n => .inr (g.pilot_word p hl n)),
      g.pilot p star,
      fun _ _ hl n => ⟨(h.seats hl n).1, g.pilot_word p hl n⟩,
      fun _ _ => g.pilot_return r p star⟩

end Wreath

end

/-! ## Supplying the wreath -/

section

open ZoomCalc Place Aurora Elastic Elastic.Symbol G.Head

variable [Request] [Design] [Forecast] [Size] [Socket] [Charter]
  [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
  [Geo.Camera] [G.Bank] [Calder]

section

variable [Zoom] {i : G.Issue} {z : Slip} {o : Office (.openSet i.y i.h)}
  (h : Office.Honest i z o)
include h

private theorem scene [Wire] : Fuse.Scene o := by
  have a := h.package.authentic
  obtain ⟨_, _, c⟩ := h.package.guide.sprite
  exact ⟨c.ready, c.tariff, c.toVenue, Fuse.Banked.mk_of c.toRecord, a.lens.geometry,
    fun he => a.admission (he.showing c.tariff.f _).sound,
    a.valid.visible.toCoinage⟩

local notation "b" => Book.openSet i.y i.h

private theorem glaze [Wire] : Roost.Glaze o := by
  intro x hx a t
  refine eventually_nhdsZ_iff.mpr ⟨101*(b).d, ?_⟩
  intro y hy
  have hd : 2*(b).dial.Hdiam ≤ 10*i.y.nextDial.Hdiam :=
    mul_le_mul_of_nonneg_right (by norm_num) i.y.nextScale.Hdiam_pos.le
  have halo : Campaign.halo i y := ((scene h).halo _ hx _ hy).trans (.of_le hd)
  funext j k
  rw [h.package.guide.legacy.venue_exact _ _ halo, h.package.guide.legacy.venue_exact _ _ halo]

private theorem cost : 3*(b).f + handle o ≤ (b).tiny := by
  rw [handle, h.package.guide.width]
  change 3*i.y.f + _ ≤ i.y.f * i.y.page.v 222.28
  eprice [i.y.pos]

end

variable [Wire] [FourierTheory] [Axis.Theory] [ClockTheory] [GraftTheory]
  [World] [Archery] [ClaspTheory]

section

variable [VentTheory] [TourTheory]

private theorem wreath [Zoom] {i z o} (h : Office.Honest i z o) : Wreath o where
  hot := h.hot
  sleet := h.sleet
  pins hs := h.pins hs Season.warm_valid
  auth := h.package.authentic
  windows _ n := (h.package.coupled.runsE n).windows.le
  buzz _ n := (h.package.coupled.runsE n).buzz
  guarded := h.guarded
  venue := h.package.guide.legacy.venue .bare
  glaze := glaze h
  valve hs := h.valve hs Season.warm_valid
  licence := h.licence
  wave hs live _ hf := h.seed_wave hs Season.warm_valid hf (fun e => (live e).elim)
  scene := scene h
  clasp := h.clasp
  awning := h.awning
  cost := cost h
  dye := Dew.dye h
  pin hs := by
    have ht := Season.warm_valid
    intro _ _ p q _ wide e z hz hy a
    exact (Office.candle h.hot h.tour hs ht (h.shunt hs ht) p q wide
      (fun _ _ hx => (e _ hx).1 _) (fun _ _ hx => (e _ hx).2 ..)).J a z hz hy

end

/-! ## Certification -/

variable [GenericTheory] [IntegrationTheory] [RawTheory] [BoilerTheory] [ButterflyTheory]

theorem buildKettleTheory [VentTheory] [TourTheory] [HullTheory] [Pane.Factory] :
    KettleTheory where
  ebb h := (wreath h).dye
  kettle h _ hs live := ((wreath h).burner hs live).kettle
  truck h := (wreath h).truck
  bridge h := (wreath h).bridge
  stock h := (wreath h).stock
  scene h := (wreath h).scene
  raft h _ he live _ := (wreath h).raft he live
  nugget h _ hs _ _ _ _ ht :=
    nugget ht ((wreath h).shock hs ht) ((wreath h).dye hs)

theorem buildKilnLaw [ArcTheory] [AfterTheory] [Avg.PassageTheory] [Pen.Press] [G.Heads]
    [KettleTheory] [HourTheory] [Bylaw] [MusterTheory] : KilnLaw where
  span := Bylaw.span
  stock := KettleTheory.stock
  hours := HourTheory.hours
  coal := HourTheory.coal
  muster := MusterTheory.muster
  grain h := (Sunray.assemble h).2.1
  dawn h := (Sunray.assemble h).1
  vega h := (Sunray.assemble h).2.2
  dew := Dew.month

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.E.Engine.Kiln.buildKettleTheory
  SmoothBranching.ADS.Ext.D.E.Engine.Kiln.buildKilnLaw

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
