module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Foundry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.DewAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Raft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Grain

/-!
# Retreat behind the vault

At a positive step:

* chamber preservation;
* the effective metric response at linear order;
* what two color tests suffice for releasing a fresh wave.

And, at a choke, the pressure laws of F.D8–9.


Then sensors (axial payment tests) and more on pricing
the pressure and on pilot samples.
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

variable {e : Age} {j : ℕ}

local notation "ret" => Ret.mac none
local notation "run" => Ret.mac (some e.j)
local notation "day" => e.showing o.toJar
local notation "payday" => Age.wage j true

structure Bay (o : Office b) (e : Age) : Prop extends Landing o e where
  roost : Roost o e
  licence : Licence o
  dye : Dye o (e.showing o.toJar)

open scoped ZoomCalc.Tablet

structure Retreat (o : Office b) (e : Age) : Prop extends Bay o e where
  latch : Latch o e
  picks {f} : Cabin o e f → ∃ (t : Tablet) (l : t → Label b.page),
    Lifts l ∧ (∀ i, CartInt (l i)) ∧ f = packetSum (fun i => pick (l i) f)

structure Shelf (o : Office b) (j : ℕ) : Prop extends Retreat o (.wage j true) where
  scales : Scales o j
  handle_cost : 3*b.f + handle o ≤ b.tiny
  shelter : Band.Shelter o.a

variable {u v : Packet b.page}

structure Rover (o : Office b) (e : Age) (v : Packet b.page) : Prop where
  cabin : Cabin o e v
  met : v.Met (o.hearth e)

structure Elder (o : Office b) (e : Age) (u : Packet b.page) : Prop extends Rover o e u where
  price : Price b.f u

theorem Elder.kindling (h : Elder o e u) : Kindling b (o.hearth e) u := ⟨h.met,h.price⟩

theorem Chalet.rover {k} (h : Chalet o e k u) : Rover o e u := ⟨h.cabin,h.met⟩

theorem Captain.elder (h : Captain o e u) : Elder o e u := ⟨h.rover,h.kindling.price⟩

theorem Plank.rover (h : Plank o j u) : Rover o payday u := ⟨h.cabin,h.met⟩

theorem Floorboard.elder (h : Floorboard o j u) : Elder o payday u := ⟨h.rover,h.price⟩

omit [Socket] in
private theorem moving_sub (h : b.Moving u) (k : b.Moving v) : b.Moving (u-v) := by
  intro a a' φ d θ θ' eq x hx
  simp only [Pi.sub_apply, map_sub]
  rw [h d eq hx, k d eq hx]

namespace Retreat

variable (g : Retreat o e)
include g

theorem zero : Elder o e 0 := ⟨⟨g.latch.zero,g.mac.zero.met⟩,.zero⟩

theorem fuel (h : Rover o e v) : MetB (o.hearth e) v :=
  ⟨h.met,g.licence.bd g.age h.cabin⟩

theorem low (h : Rover o e v) : Drafted o e v := cabin_drafted g.latch.late h.cabin

theorem hotSip (h : Rover o e v) : Sip o e v := ⟨g.fuel h,g.low h⟩

theorem hotCup (h : Elder o e u) : Cup o e u := ⟨h.kindling,g.low h.toRover⟩

section Cabin

variable [VentTheory] [ButterflyTheory] [Axis.Theory] [FourierTheory]

theorem stress (hu : Elder o e u) : Cabin o e (Kiln.stress o.rig u) := by
  have h := g.mac.pour hu.kindling
  have z := g.mac.pour g.mac.zero
  refine ⟨h.feedback.has.sub g.mac.stable z.feedback.has,
    fun a x => (h.symm a x).sub (z.symm a x),
    moving_sub (g.mac.moves hu.kindling hu.cabin.move).F
      (g.mac.moves g.mac.zero g.latch.zero.move).F, fun n => ?_⟩
  exact by_contra fun hx => n (g.roost.stress_out g.latch.late (g.hotCup hu) hu.cabin hx _ _)

theorem retreat (hu : Elder o e u)
    {σ : Type} [Finite σ] {v : σ → Packet b.page} (hv : ∀ i, Rover o e (v i))
    {I : Finset σ} (hne : I.Nonempty) :
    Rover o e (mold o.rig ret u v I).y ∧ Cabin o e (mold o.rig ret u v I).F := by
  have h := g.mac.mold hu.kindling (fun i => g.fuel (hv i)) I
  have moves := h.moves hu.cabin.move (fun i => (hv i).cabin.move)
  have hold := fun {x} => g.roost.toast_out g.latch.late (g.hotCup hu)
    (fun i => g.hotSip (hv i)) (fun i => (hv i).cabin) hne (x := x)
  exact ⟨⟨⟨h.met.has,h.met.symm,moves.y,fun n => by_contra fun hx => n ((hold hx).1 _ _)⟩,
      h.met⟩,
    h.feedback.has,h.symm,moves.F,fun n => by_contra fun hx => n ((hold hx).2 _ _)⟩

theorem tremor (hu : Elder o e u) (hv : Rover o e v) :
    Rover o e (Kiln.tremor o u v) :=
  (g.retreat hu (fun _ : Unit => hv) Finset.univ_nonempty).1

theorem force (hu : Elder o e u) (hv : Rover o e v) :
    Cabin o e (Kiln.force o.rig u v) :=
  (g.retreat hu (fun _ : Unit => hv) Finset.univ_nonempty).2

end Cabin

/-! ## Retained metric -/

theorem tt_center (hv : Cabin o e v) : tt o (center v) = center v := by
  have hc := g.latch.center_law.closed hv
  rw [← g.latch.keep_core_center hv, g.latch.tt_keep hc, g.latch.keep_core_tt hc]

theorem center_wave (hv : Rover o e v) (hc : center v = 0) :
    (o.hearth e).Wave v := by
  have hw := (g.mac.wild (g.fuel hv)).wave
  change (o.hearth e).Wave (v-center v) at hw
  rwa [hc, sub_zero] at hw

theorem fresh_wave {k} (hk : Channel.base ∉ k) (hv : Chalet o e k v) :
    (o.hearth e).Wave v := by
  apply g.center_wave hv.rover
  rw [← hv.kin, g.latch.center_keep hv.cabin]
  refine g.latch.keep_out (g.latch.center_law.closed hv.cabin)
    (g.latch.keep_core_center hv.cabin) (Set.disjoint_left.mpr ?_)
  rintro _ (rfl : _ = Channel.base)
  exact hk

variable [Axis.Theory] [GraftTheory] [ClockTheory]

theorem seed_lock (hv : Rover o e v) (ht : tt o v = v)
    (hw : (o.hearth e).Wave v) :
    buzz o.rig ret v = v := by
  rw [g.cast.tt_wave g.latch.late g.latch hw hv.cabin, ht]

theorem input_buzz (hv : Rover o e v) :
    buzz o.rig ret v.split.2 = tt o v - center v := by
  rw [g.cast.tt_wave g.latch.late g.latch (g.mac.wild (g.fuel hv)).wave
    (g.latch.sub hv.cabin (g.latch.center_law.closed hv.cabin))]
  change tt o (v-center v) = _
  rw [(linear_tt o).map_sub,g.tt_center hv.cabin]

theorem tremor_tt [VentTheory] [ButterflyTheory] [FourierTheory]
    (hu : Elder o e u) (hv : Rover o e v) :
    tt o (Kiln.tremor o u v) = tt o v - center v := by
  have h := (g.mac.frozen hu.kindling (g.fuel hv)).feedback
  exact (g.cast.tt_wave g.latch.late g.latch h.wave (g.tremor hu hv).cabin).symm.trans
    (((g.mac.buzzer _).lock h).trans (g.input_buzz hv))

end Retreat

/-! ## Releasing a fresh wave -/

section
omit [Size] [Socket] [Zoom]

theorem base_not_fresh : (Channel.base : Channel m) ∉ Kin.fresh j := by
  rintro ⟨r,eq,_⟩
  cases eq

theorem fresh_host {c : Channel m} (h : c ∈ Kin.ret) :
    c ∈ Kin.fresh j ↔ c ∉ Kin.host j := by
  constructor
  · rintro ⟨r,rfl,p⟩ (h | ⟨r',h,q⟩)
    · cases h
    cases h
    exact p.not_gt q
  · rintro n
    rcases h with h | ⟨r,rfl⟩
    · exact (n (.inl h)).elim
    exact ⟨_,rfl,le_of_not_gt fun q => n (.inr ⟨_,rfl,q⟩)⟩

end

theorem Exiled.claim_fresh (c : Latch o e) (hv : Cabin o e v) (tv : Kiln.tt o v = v)
    (ex : Exiled (.host j) v) :
    keep (.fresh j) v = v := by
  have r := c.keep_ret_tt hv
  rw [tv] at r
  exact (c.keep_eq hv _).mpr fun _ _ hl n =>
    (fresh_host ((c.keep_eq hv _).mp r _ _ hl n)).mpr (ex hl n)

theorem Exiled.claim_host (c : Latch o e) (hv : Cabin o e v) (tv : Kiln.tt o v = v)
    (ex : Exiled (.fresh j) v) :
    keep (.host j) v = v := by
  have r := c.keep_ret_tt hv
  rw [tv] at r
  exact (c.keep_eq hv _).mpr fun _ _ hl n => by_contra fun bad =>
    ex hl n ((fresh_host ((c.keep_eq hv _).mp r _ _ hl n)).mpr bad)

theorem Exiled.empty {k} (c : Latch o e) (hv : Cabin o e v)
    (ex : Exiled k v) : keep k v = 0 := by
  have e : keep kᶜ v = v := (c.keep_eq hv _).mpr fun _ _ hl n => ex hl n
  exact c.keep_out hv e disjoint_compl_left

section

local notation "p" => primary o.rig e.j u v

section
variable (o e u v)

/-- Coherence after retaining just the primary. -/
structure Reprise : Prop where
  shed : Exiled (.host e.j) (heel o run u v)
  heel_cabin : Cabin o e (heel o run u v)
  tt : p = Kiln.tt o (heel o run u v)
  fresh : Chalet o e (.fresh e.j) p
  feedback : (o.hearth e).Feedback (o.rig.furnace run) v (tremor o u p) (force o.rig u p)
  full : (o.hearth e).Feedback (o.rig.furnace .full) v (tremor o u p) (force o.rig u p)
  y : heel o run u v = tremor o u p
  F : toe o run u v = force o.rig u p

end

theorem Retreat.repose [BoilerTheory] [Axis.Theory] [FourierTheory]
    (g : Retreat o e) (hu : Elder o e u)
    (ey : Exiled (.fresh e.j) (bake o.rig u).y)
    (ef : Exiled (.fresh e.j) (bake o.rig u).F) :
    ice o ret u = ice o run u :=
  let ⟨dy,df⟩ := g.draftPour hu.kindling (g.low hu.toRover)
  ice_transfer g.mac g.launch hu.kindling
    (g.cast.stay g.latch.late (g.mac.pour hu.kindling).feedback dy df ey ef)

variable [Axis.Theory] [FourierTheory] [ClockTheory] [GraftTheory]

theorem Retreat.reprise (g : Retreat o e) (hu : Elder o e u)
    (base : ice o ret u = ice o run u)
    (hv : Chalet o e (.fresh e.j) v)
    (ey : Exiled (.host e.j) (heel o run u v))
    (ef : Exiled (.host e.j) (toe o run u v)) :
    Reprise o e u v := by
  have fuel := g.fuel hv.rover
  have wave := g.fresh_wave base_not_fresh hv
  have owns := g.seed_lock hv.rover hv.tt wave
  have fb := shot_feedback g.launch hu.kindling fuel wave
  have full := g.cast.unbind fb ey ef
  obtain ⟨y,f⟩ := rise g.cast.toSpillway g.launch g.mac hu.kindling fuel wave owns base full
  have prod := g.launch.mold hu.kindling (fun _ : Unit => fuel) Finset.univ
  have dy := (g.draftHeel hu.kindling fuel (g.low hu.toRover) (g.low hv.rover)).1
  have hy : Cabin o e (heel o run u v) :=
    ⟨prod.met.has,prod.met.symm,(prod.moves hu.cabin.move (fun _ => hv.cabin.move)).y,
      fun n => ey.vault g.latch.late prod.met.has dy n⟩
  have t : p = tt o (heel o run u v) := g.cast.tt_wave g.latch.late g.latch fb.wave hy
  rw [y,f] at fb full
  refine ⟨ey, hy, t, ?_,fb,full,y,f⟩
  rw [t]
  have cab := g.latch.tt_law.closed hy
  have tt' := g.latch.tt_tt hy
  exact ⟨cab,g.latch.tt_law.met hy prod.met, tt',
    (ey.tt g.latch hy).claim_fresh g.latch cab tt'⟩

end

theorem Reprise.ripcord (g : Retreat o payday) (r : Reprise o payday u v) :
    Ripcord o j u v (primary o.rig j u v) where
  fresh := r.fresh
  wave := r.y ▸ r.shed.empty g.latch r.heel_cabin
  free a := by
    have h := r.full.fixed a
    change _ = _ + (o.rig.dock.ops .full).C _ - (o.rig.dock.ops .full).T _ at h
    rw [g.cast.safe.ops_full] at h
    exact h

/-! ## On a wage -/

omit [Size] [Socket] in
private theorem tiny_allow (h : 0 < b.f) : 3*b.f ≤ b.tiny := by eprice [h]

theorem Incumbent.captain (h : Incumbent o j u) : Captain o payday u := by
  have hp := Band.f_pos b
  exact ⟨⟨h.cabin,h.met,h.tt,h.host⟩,h.off,fun n => h.crop n,h.price.mono (by eprice [hp])⟩

theorem LevelLaw.tabulate {ι : Type} {p}
    {P : Packet b.page → ι → KC} {L : Packet b.page → Packet b.page → ι → KC}
    (h : ∀ i, LevelLaw o j (fun u => P u i) (fun u v => L u v i) p) :
    LevelLaw o j P L p where
  zero := funext fun i => (h i).zero
  add a b c := funext fun i => (h i).add a b c
  smul a b c := funext fun i => (h i).smul a b c
  price a b c i := (h i).price a b c
  lip a b c i := (h i).lip a b c
  lipL a b c d e i := (h i).lipL a b c d e
  first a b c d e i := (h i).first a b c d e

section
variable {A : Type} [AddCommGroup A] [Prices A] [Arcs A] [Module K A] [Module KC A]
  [PriceGroup A]
variable {spec : TabSpec A} {P : Packet b.page → A} {J : Slots b A}

theorem Calorie.level (c : Calorie b (o.hearth payday) spec P J)
    (g : Retreat o payday) {p} (hp : 3*b.f ≤ p) {Q}
    (zero : Q 0 = 0) (eq : ∀ u v, Q u - Q v = P u - P v) :
    LevelLaw o j Q (fun u v => J Unit u (fun _ => v) Finset.univ) p where
  zero := zero
  add hu hv hw := c.one_add hu.kindling (g.fuel hv.rover) (g.fuel hw.rover)
  smul hu hv := c.one_smul hu.kindling (g.fuel hv.rover)
  price hu hv he := (c.one_price hu.kindling hv.met he).mono (by linarith only [hp,c.pos])
  lip hu hv he := by
    rw [eq]
    exact (c.lip hu.kindling hv.kindling he).mono (by linarith only [hp,c.pos])
  lipL hu hu' hv he hq :=
    (c.one_lip hu.kindling hu'.kindling hv.met hq he).mono (by linarith only [hp,c.pos])
  first {u v w r q} hu hv hw hq hr := by
    rw [eq, add_comm (min q r), min_comm q r]
    have mv : Price (max q b.f) v :=
      (le_total q b.f).elim (fun h => (max_eq_right h).symm ▸ hv.price)
        (fun h => (max_eq_left h).symm ▸ hq)
    exact (c.first hu.kindling hv.kindling hw.kindling mv hr (le_max_right ..)).mono
      (sub_le_sub (add_le_add (le_max_left ..) (min_le_min_left _ (le_max_left ..))) hp)

end

namespace Shelf
variable (g : Shelf o j)
include g

theorem vacant : Incumbent o j 0 :=
  ⟨g.latch.zero,g.zero.met,tt_zero _,keep_zero _,off_zero _,companion_zero,
    fun n => (n (by rw [keep_zero]; rfl)).elim,.zero⟩

theorem plus (hu : Floorboard o j u) (hv : Floorboard o j v) :
    Floorboard o j (u+v) :=
  ⟨⟨g.latch.add hu.cabin hv.cabin, hu.met.add g.mac.stable hv.met⟩, hu.price.add hv.price⟩

theorem bill {p} (hp : Walk b p) (a) :
    LevelLaw o j (fun u => billJ o u a p) (fun u v => forceJ o u v a p) := by
  have zero : billJ o 0 a p = 0 := by
    unfold billJ
    rw [feeZ_congr hp (show ∀ q, Walk b q → ticket o 0 a q = (0 : Microwave.AXJet b.page) a q
      from fun _ h => g.mac.ticket_nominal h a), feeZ_zero]
    rfl
  exact LevelLaw.tabulate fun i => (g.mac.fee a hp i).level g.toRetreat (tiny_allow g.pos)
    (congrFun zero i) (fun _ _ => rfl)

variable [VentTheory] [ButterflyTheory] [Axis.Theory] [FourierTheory]

theorem split (hu : Floorboard o j u) {σ : Type} [Finite σ]
    {v : σ → Packet b.page} (hv : ∀ i, Plank o j (v i)) {I : Finset σ}
    (hne : I.Nonempty) : Cabin o payday (jet o.rig u v I) :=
  (g.retreat hu.elder (fun i => (hv i).rover) hne).2

theorem calm (hv : Plank o j v) : Calm o v := by
  have cy := (g.tremor g.zero hv.rover).cabin
  have cf := g.force g.zero hv.rover
  exact ⟨g.scales.lin hv.cabin hv.met,
    (g.latch.keep_core_pay cf).trans (g.scales.lzero_core hv.cabin hv.met cy cf),
    fun e => g.scales.lzero_off hv.cabin hv.met e cy cf⟩

private theorem pre : FloorLaw o j (stress o.rig) (force o.rig) (3*b.f) where
  toLevelLaw := g.mac.F.level g.toRetreat le_rfl (sub_self _)
    (fun _ _ => sub_sub_sub_cancel_right ..)
  cabin hu := g.stress hu.elder
  cabinL hu hv := g.force hu.elder hv.rover
  real hu he := by
    rw [stress, linear_companion.map_sub]
    exact congrArg₂ _ (g.mac.companion_pour hu.kindling hu.kindling he).F
      (g.mac.companion_pour g.mac.zero g.mac.zero companion_zero).F
  realL hu hv he hf :=
    (g.mac.companion hu.kindling hu.kindling (fun _ : Unit => g.fuel hv.rover)
      (fun _ => g.fuel hv.rover) he (fun _ => hf) Finset.univ).F
  germ hu hu' := g.roost.stress_cart (g.hotCup hu.elder) (g.hotCup hu'.elder)
  germL hu hu' hv hv' h k :=
    (g.roost.serve_cart (g.hotCup hu.elder) (g.hotCup hu'.elder)
      (fun _ : Unit => g.hotSip hv.rover) (fun _ => g.hotSip hv'.rover) h (fun _ => k) Finset.univ).2
  rear hu hu' h := g.roost.stress_rear (g.hotCup hu.elder) (g.hotCup hu'.elder) h

theorem raw : FloorLaw o j (stress o.rig) (force o.rig) :=
  g.pre.raise_loss (tiny_allow g.pos)

theorem paid : FloorLaw o j (pressure o) (forceP o) :=
  g.pre.pay g.latch (fun _ _ h k => g.plus h k) g.handle_cost

theorem choke (hu : Floorboard o j u) (hv : Plank o j v)
    (h : Snowline o j v) : Snowline o j (force o.rig u v) :=
  fun _ _ => g.raw.choke g.shelter ⟨g.zero.cabin,g.zero.met⟩ hu hv h

theorem still [ClockTheory] [GraftTheory]
    (hu : Floorboard o j u) (hv : Plank o j v) (he : tt o v = v) :
    Still o j u v := by
  have r := g.tremor hu.elder hv.rover
  have fb := (g.mac.frozen hu.kindling (g.fuel hv.rover)).feedback
  exact ⟨⟨r.cabin,r.met⟩,center_of_wave fb.wave,
    (g.tremor_tt hu.elder hv.rover).trans (congrArg (· - center v) he), fb⟩

end Shelf

/-! ## Fresh seeds -/

namespace Retreat
variable (g : Retreat o e) {F : Kick o.a}
include g

theorem seed [FourierTheory] (hf : (day).Contract F) (fresh : ∀ k, F k ≠ 0 → e.j ≤ k.r.node.date.val) :
    Chalet o e (.fresh e.j) (o.seed F) := by
  have slot {d l} (hl : CartInt l) (n : Packet.seats (o.seed F) d l ≠ 0) :
      Vault o d.2.2 ∧ channel l.1 ∈ Kin.fresh e.j := by
    obtain ⟨k,key,voice,rfl⟩ := g.speaks hf hl n
    have r := g.read voice
    exact ⟨g.roost.buttress.vault g.latch.late voice (fresh _ key),
      k.r, show channel k.code = _ by rw [channel, ite_eq_right r.ne, ite_eq_left r.single, r.point],
      fresh _ key⟩
  have m := g.seed_met hf
  have cab : Cabin o e (o.seed F) := by
    refine ⟨m.has,m.symm,g.kettle.seed_moves hf, ?_⟩
    intro a z n
    by_contra hn
    apply n
    have eq : AtCart z.2 (o.seed F) 0 := by
      refine Facet.ext (album m.has) (album g.zero.met.has) (fun _ _ => Facet.flat_snap.mpr ?_)
      intro _ hl
      rw [seats_zero]
      exact by_contra fun ne => hn (slot hl ne).1
    exact eq a z.1
  refine ⟨cab,m,?_,(g.latch.keep_eq cab _).mpr (fun _ _ hl n => (slot hl n).2)⟩
  refine g.latch.ext (g.latch.tt_law.closed cab) cab (fun d l hl => ?_)
  rw [g.latch.out_tt cab _ hl]
  by_cases h : Packet.seats (o.seed F) d l = 0
  · rw [h, fig_zero]
  exact (g.seed_slot hf hl h).symm

end Retreat

/-! ## A pick induction for fresh directions -/

section

/-- The fresh derivative satisfies a host-exclusion and optical silence rule. -/
structure Thin (o : Office b) (j : ℕ) (t : Ret) (u v : Packet b.page) : Prop where
  y : Exiled (.host j) (heel o t u v)
  F : Exiled (.host j) (toe o t u v)
  silence {p} : Walk b p → ∀ a,
    ticketRet o t u (fun _ : Unit => v) Finset.univ a p = 0

variable [GenericTheory] [IntegrationTheory]

theorem Exiled.sum {X R : Type} [Reps X R] [Tabular X]
    {k} {f : X → Packet m}
    (hl : LiftsPacket f) (ex : ∀ i, Exiled k (f i)) :
    Exiled k (packetSum f) := by
  intro d l h n mem
  apply n
  refine (seat_integral (hl.mono (Set.subset_univ _)) d l).trans ?_
  exact (congrArg _ (funext fun i => by_contra fun nz => @ex i d _ h nz mem)).trans
    (integralZ_zero _)

theorem Thin.sum {t} (T : Thermal o s .warm t)
    (hu : Kindling b (o.house s .warm) u) (hv : MetB (o.house s .warm) v)
    {X R : Type} [Reps X R] [Tabular X] {f}
    (hw : Bunch (o.house s .warm) (X := X) f) (he : v = packetSum f)
    (ex : ∀ i, Thin o j t u (f i)) : Thin o j t u v := by
  have h := T.lifts (fun _ => hu) (Bunch.const T.stable hu.metB).lift
    (fun _ : Unit => hw) Finset.univ
  constructor
  · rw [heel, T.y.one_rider hu hv hw he]
    exact Exiled.sum h.y (fun i => (ex i).y)
  · rw [toe, T.F.one_rider hu hv hw he]
    exact Exiled.sum h.F (fun i => (ex i).F)
  · intro p hp a
    funext q
    refine ((T.arrow a hp q).one_rider hu hv hw he).trans ?_
    exact (congrArg _ (funext fun i => congrFun ((ex i).silence hp a) q)).trans
      (integralZ_zero _)

omit [GenericTheory] [IntegrationTheory] in
theorem Thin.zero {t} (T : Thermal o s .warm t)
    (hu : Kindling b (o.house s .warm) u) :
    Thin o j t u 0 where
  y := by rw [heel, T.y.one_zero hu]; exact Routed.zero
  F := by rw [toe, T.F.one_zero hu]; exact Routed.zero
  silence hp a := funext fun q => (T.arrow a hp q).one_zero hu

/-- Check exclusion on one occupied label at a time. -/
theorem Retreat.thin {date} (g : Retreat o e) (hu : Elder o e u)
    (hv : Rover o e v)
    (h : ∀ d l, CartInt l → v.seats d l ≠ 0 → Rover o e (pick l v) →
      Thin o j (.mac date) u (pick l v)) :
    Thin o j (.mac date) u v := by
  obtain ⟨t,l,hl,il,he⟩ := g.picks hv.cabin
  have lift := g.latch.lift_pick il hl (fun _ => hv.cabin)
    (Bunch.const g.mac.stable (g.fuel hv)).lift
  have rover i : Rover o e (pick (l i) v) :=
    ⟨(g.latch.pick_law _).closed hv.cabin,(g.latch.pick_law _).met hv.cabin hv.met⟩
  refine Thin.sum (g.thermal date) hu.kindling (g.fuel hv)
    ⟨fun i => (rover i).met,lift,
      g.licence.bdTab g.age (fun i => (rover i).cabin) lift⟩ he (fun i => ?_)
  by_cases q : ∃ d, v.seats d (l i) ≠ 0
  · obtain ⟨_,n⟩ := q
    exact h _ _ (il i) n (rover i)
  push Not at q
  have z : pick (l i) v = 0 := by
    refine g.latch.ext (rover i).cabin g.latch.zero (fun d k hk => ?_)
    rw [g.latch.out_pick hv.cabin _ _ hk, seats_zero]
    split
    · subst k
      exact q d
    rfl
  rw [z]
  exact Thin.zero (g.thermal _) hu.kindling

end

/-! ## Color tests for parity -/

/-- A linear meter distinguishing the fresh and host chambers.
No rule for the nonretained channels. -/
structure Meter (o : Office b) (e : Age) (n : ℕ) (c : Label b.page →ₗ[K] Label b.page) :
    Prop where
  stale {d l} : (e.showing o.toJar).Admits d l → channel l.1 ∈ Kin.host n → c l = 0
  hot {d l} : (e.showing o.toJar).Admits d l → channel l.1 ∈ Kin.fresh n → c l ≠ 0

variable {c : Label b.page →ₗ[K] Label b.page}

namespace Meter

variable (h : Meter o e j c)
include h

theorem clear (r : Latch o e) (hv : Cabin o e v) (ev : keep (.host j) v = v) :
    Color c 0 v :=
  fun _ _ hl nz => h.stale (Cast.admits hv.has hl nz) ((r.keep_eq hv _).mp ev _ _ hl nz)

theorem old (hv : (o.hearth e).Has v) (cv : Color c 0 v) :
    Exiled (.fresh j) v :=
  fun _ _ hl nz b => h.hot (Cast.admits hv hl nz) b (cv hl nz)

theorem new (hv : (o.hearth e).Has v) {w} (ne : w ≠ 0) (cv : Color c w v) :
    Exiled (.host j) v :=
  fun _ _ hl nz b => ne ((cv hl nz).symm.trans (h.stale (Cast.admits hv hl nz) b))

end Meter

namespace Bay
variable (g : Bay o e)
include g

theorem dye_slots {σ : Type} [Finite σ] {t} (ht : t ≠ .full)
    {v : σ → Packet b.page} {w : σ → Label b.page}
    (hu : Kindling b (o.hearth e) u) (cu : Color c 0 u)
    (hv : ∀ i, MetB (o.hearth e) (v i)) (cv : ∀ i, Color c (w i) (v i)) (I : Finset σ) :
    Dyed o c (∑ i ∈ I, w i) (mold o.rig t u v I) (ticketRet o t u v I) :=
  g.dye.color Season.warm_valid ht hu.met hu.price (fun i => (hv i).met)
    (fun i => (hv i).bd) cu cv I

theorem dye_one {w} (hu : Kindling b (o.hearth e) u) (cu : Color c 0 u)
    (hv : MetB (o.hearth e) v) (cv : Color c w v) (date) :
    Dyed o c w (mold o.rig (.mac date) u (fun _ : Unit => v) Finset.univ)
      (ticketRet o (.mac date) u (fun _ : Unit => v) Finset.univ) := by
  simpa using g.dye_slots (t := .mac date) (by simp) hu cu (fun _ : Unit => hv)
    (fun _ => cv) Finset.univ

end Bay

namespace Retreat
variable (g : Retreat o e) (mtr : Meter o e j c)
include g mtr

theorem stay (hu : Elder o e u) (eu : keep (.host j) u = u) :
    Exiled (.fresh j) (bake o.rig u).y ∧ Exiled (.fresh j) (bake o.rig u).F := by
  have cu := mtr.clear g.latch hu.cabin eu
  have d := g.dye_slots (t := ret) (by simp) hu.kindling cu (fun _ : Unit => hu.kindling.metB)
    (fun _ => cu) ∅
  rw [Finset.sum_empty, mold_empty] at d
  have h := (g.mac.pour hu.kindling).feedback
  exact ⟨mtr.old h.wave.has d.y,mtr.old h.has d.F⟩

theorem parity (hu : Elder o e u) (eu : keep (.host j) u = u) :
    Exiled (.fresh j) (Kiln.stress o.rig u) := by
  rw [Kiln.stress, sub_eq_add_neg, ← neg_one_smul KC]
  exact (g.stay mtr hu eu).2.add ((g.stay mtr g.zero (keep_zero _)).2.smul _)

theorem parity_old (hu : Elder o e u) (eu : keep (.host j) u = u)
    (hv : Rover o e v) (ev : keep (.host j) v = v) :
    Exiled (.fresh j) (Kiln.force o.rig u v) :=
  mtr.old (g.mac.frozen hu.kindling (g.fuel hv)).feedback.has
    (g.dye_one hu.kindling (mtr.clear g.latch hu.cabin eu) (g.fuel hv)
      (mtr.clear g.latch hv.cabin ev) none).F

variable [GenericTheory] [IntegrationTheory]

theorem fresh (hu : Elder o e u) (eu : keep (.host j) u = u)
    (hv : Rover o e v) (ev : keep (.fresh j) v = v) (date) :
    Thin o j (.mac date) u v := by
  apply g.thin hu hv
  intro d l hl nz rover
  have n := mtr.hot (Cast.admits hv.cabin.has hl nz)
    ((g.latch.keep_eq hv.cabin _).mp ev _ _ hl nz)
  have cp : Color c (c l) (pick l v) := by
    intro _ k hk s
    rw [g.latch.out_pick hv.cabin _ _ hk] at s
    exact congrArg c (by_contra fun ne => s (ite_eq_right ne))
  have dy := g.dye_one hu.kindling (mtr.clear g.latch hu.cabin eu)
    (g.fuel rover) cp date
  have fb := ((g.thermal date).frozen hu.kindling (g.fuel rover)).feedback
  exact ⟨mtr.new fb.wave.has n dy.y, mtr.new fb.has n dy.F, fun hp a => dy.ticket n a hp⟩

omit mtr in
theorem release [BoilerTheory] [Axis.Theory] [FourierTheory] [GraftTheory] [ClockTheory]
    (meter : Meter o e e.j c)
    (hu : Elder o e u) (eu : keep (.host e.j) u = u)
    (hv : Chalet o e (.fresh e.j) v) : Reprise o e u v :=
  let ⟨ey,ef⟩ := g.stay meter hu eu
  let thin := g.fresh meter hu eu hv.rover hv.kin (some e.j)
  g.reprise hu (g.repose hu ey ef) hv thin.y thin.F

end Retreat

theorem Shelf.crossbar [VentTheory] [ButterflyTheory] [Axis.Theory] [FourierTheory]
    [GenericTheory] [IntegrationTheory]
    {n} (g : Shelf o j) (mtr : Meter o payday n c)
    (hu : Floorboard o j u) (eu : keep (.host n) u = u) :
    Crossbar o j u n where
  past := by
    have h := g.stress hu.elder
    exact ((g.parity mtr hu.elder eu).pay g.latch h).claim_host g.latch
      (g.latch.pay_law.closed h) (g.latch.tt_pay h)
  pastL hv ev := by
    have h := g.force hu.elder hv.rover
    exact ((g.parity_old mtr hu.elder eu hv.rover ev).pay g.latch h).claim_host g.latch
      (g.latch.pay_law.closed h) (g.latch.tt_pay h)
  newL hv ev := by
    have h := g.force hu.elder hv.rover
    exact ((g.fresh mtr hu.elder eu hv.rover ev none).F.pay g.latch h).claim_fresh g.latch
      (g.latch.pay_law.closed h) (g.latch.tt_pay h)
  bill hv ev _ hp a := by
    have thin := g.fresh mtr hu.elder eu hv.rover ev none
    refine Eq.trans (feeZ_congr (G := 0) hp (fun _ h => thin.silence h a)) ?_
    rw [feeZ_zero]
    rfl

end

/-!
# Sensors

Three ways of following a location or charge.

* Compare a sky locally with one shifted sky, matching slots:
  if base waves and directions pay on a small neighborhood,
  so do pressure jets at its center. Similarly at pilot for pitches.
* A mint flows additively, through the primary too. This also
  lets us operate the switch between release and retention here,
  since the kinematics use a color meter.
* An optical jet is liable only if the slot gauges are challenged.
  For this we will use a gate. Here we show how to take sky symmetry
  of the actual solves under screening and test jet coefficients,
  and we similarly treat spacetime locality.

More assembly of F.D8–9,
including all pressure laws.
-/

open ZoomCalc Place Aurora
open scoped Classical

open Kiln.Fuse Aurora.Fuse
open scoped ArrayFast
variable [Zoom]

private theorem write_shift {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (L : A →ₗ[K] K) : ∃ z, ∀ x, waveZ x z = KC.phase (L x) := by
  let := Fintype.ofFinite (Cart.Index A)
  let w := Cart.coord.symm (fun i => L (Cart.unit i))
  have h (x : A) : pairZ x w = L x := by
    rw [pairZ_eq, show Cart.coord w = _ from Cart.coord.apply_symm_apply _]
    simp_rw [← smul_eq_mul, ← L.map_smul, ← map_sum, Cart.sum_coord]
  refine ⟨(2*K.pi)⁻¹ • w, fun x => ?_⟩
  rw [waveZ, pairZ_smul_right, h, KC.wave,
    mul_inv_cancel_left₀ (mul_ne_zero (by norm_num) K.pi_ne_zero)]

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket]
    {b : Book} {o : Office b} {e : Age} {f : Packet b.page}

variable {m : Menu}

def QuietCore (f : Packet m) : Prop :=
  ∀ a t, Clock.mean (f (a + Pi.single 1 t)) = Clock.mean (f a)

section
variable [FourierTheory]

theorem center_seat_zero (f : Packet m) (d : PixelSite) :
    (center f).seats d 0 = Clock.mean (f d.1) d.2.2 :=
  (fourierCoeffZ_const (Clock.mean (f d.1) d.2.2) (CartInt.zero (A := Label m))).trans (ite_eq_left rfl)

theorem Captain.quietCore (hf : Captain o e f) (h : Latch o e) : QuietCore f := by
  have hp : PureTone o (center f) 0 := by
    rw [← h.off_eq_zero (h.center_law.closed hf.cabin), ← h.center_off hf.cabin, hf.off,
      center_zero]
  intro a t
  funext x
  have hm : channel (0 : Code b.page K) ∈ Kin.ret := by
    rw [channel, ite_eq_left rfl]
    exact .inl rfl
  have he := hp .zero hm (a,0,x) t
  rw [center_seat_zero, center_seat_zero, Prod.fst_zero, coin_zero,
    zero_mul, add_zero, zero_mul, KC.phase_zero, one_smul] at he
  exact he

theorem no_core_mean (h : Latch o e) (hf : Cabin o e f) {k} (hk : keep k f = f)
    (hn : Channel.base ∉ k) (a) : Clock.mean (f a) = 0 := by
  have hr : keep k (center f) = center f := by rw [← h.center_keep hf, hk]
  funext x
  change Clock.mean (f a) x = 0
  rw [← center_seat_zero f (a,0,x)]
  exact by_contra fun ne => hn (by
    have w := (h.keep_eq (h.center_law.closed hf) k).mp hr _ _ .zero ne
    rwa [Prod.fst_zero, channel, ite_eq_left rfl] at w)

theorem fresh_mean {j} (h : Latch o e) (hf : Cabin o e f)
    (hk : keep (.fresh j) f = f) (a) : Clock.mean (f a) = 0 :=
  no_core_mean h hf hk (by rintro ⟨_,h,_⟩; cases h) a

namespace Roost

open Filter

variable [VentTheory] [ButterflyTheory] [Axis.Theory]

/-- Venue through fixed sky-pillars near Lit. -/
def Glaze (o : Office b) : Prop :=
  ∀ x, b.Lit x → ∀ a t,
    ∀ᶠ y in nhdsZ x, o.oracle.venue (a + Pi.single 1 t) y = o.oracle.venue a y

variable (r : Roost o e) (glaze : Glaze o)
    {σ : Type} [Finite σ] {u} {v : σ → Packet b.page}

include r glaze

theorem photo_hears
    (hu : Cup o e u) (hv : ∀ i, Sip o e (v i))
    (qu : QuietCore u) (qv : ∀ i, QuietCore (v i))
    {I d L} (hears : Hearing u v I d L)
    (hx : b.Lit d.2.2) {l} (hl : CartInt l) (t : K) :
    (photo o u v I).seats (north d t) l =
      KC.phase (L l.1 * t) • (photo o u v I).seats d l := by
  obtain ⟨z,hz⟩ := write_shift (t • L.comp (LinearMap.fst K _ (G.Head.Score b.page K)))
  let p : Facet b.page := ⟨d.1 + Pi.single 1 t, d.1, d.2.1, z⟩
  have ephase (l) : KC.phase (L l.1*t) = waveZ l p.shift := by
    rw [mul_comm]
    exact (hz l).symm
  have like {f} (q : QuietCore f) (wing : Rings b d L f) :
      ∀ᶠ y in nhdsZ d.2.2, p.Like y f f := by
    filter_upwards [disc_mem_nhdsZ (100*b.d)] with y hy
    refine ⟨congrFun (q ..) _, fun k hk => ?_⟩
    rw [← ephase]
    refine wing (d' := (d.1,d.2.1,y)) ?_ hk t
    exact High.pair (by rw [sub_self]; exact .zero)
      (High.pair (by rw [sub_self]; exact .zero) hy)
  have venue := glaze _ hx d.1 t
  have lv := fun i hi => like (qv i) (hears.2 i hi)
  have h := (r.serve hu hu hv hv (p := p) venue (like qu hears.1) lv).2 l hl
  rw [ephase, photo]
  split
  · exact h
  · have z := (r.serve r.cup_zero r.cup_zero hv hv (p := p)
      venue (Eventually.of_forall fun _ => .zero _) lv).2 l hl
    rename_i nh
    rw [Finset.not_nonempty_iff_eq_empty] at nh
    simp only [nh, toast, mold, Furnace.response_empty] at h z
    rw [stress, linear_seats.map_sub]
    simp only [Pi.sub_apply, smul_sub]
    exact congrArg₂ (·-·) h z

/-! ## Chords -/

theorem chord (late : e.stage = .late)
    (hv : ∀ i, Sip o e (v i)) (cv : ∀ i, Cabin o e (v i))
    (mean : ∀ i a, Clock.mean (v i a) = 0)
    {ζ : σ → K} (sing : ∀ i, Sings (v i) (ζ i))
    {I} (hi : Finset.Nonempty I)
    (scale : ∀ g : σ → KC, let w := fun i => g i • v i
      (∀ i, Sip o e (w i)) ∧
      (toast o 0 w I).y = (∏ i ∈ I, g i) • (toast o 0 v I).y ∧
      (toast o 0 w I).F = (∏ i ∈ I, g i) • (toast o 0 v I).F) :
    Sings (toast o 0 v I).y (∑ i ∈ I, ζ i) ∧ Sings (toast o 0 v I).F (∑ i ∈ I, ζ i) := by
  let Ear (d : PixelSite) (t : K) (f : Packet b.page) : Prop :=
    ∀ l, CartInt l →
      f.seats (north d t) l = KC.phase ((∑ i ∈ I, ζ i)*t) • f.seats d l
  suffices ∀ d t, Ear d t (toast o 0 v I).y ∧ Ear d t (toast o 0 v I).F from
    ⟨fun d l hl t => (this d t).1 l hl, fun d l hl t => (this d t).2 l hl⟩
  rintro ⟨a,θ,x⟩ t
  by_cases hx : b.Lit x
  · let p : Facet b.page := ⟨a + Pi.single 1 t,a,θ,0⟩
    have wave (l) : waveZ l p.shift = 1 := by simp [p]
    let g (i) := KC.phase (ζ i*t)
    obtain ⟨w,ys,fs⟩ := scale g
    have like (i) (_ : i ∈ I) : ∀ᶠ y in nhdsZ x, p.Like y (v i) (g i • v i) := by
      refine Eventually.of_forall fun y => ⟨?_, fun l hl => ?_⟩
      · rw [mean]
        change (0 : KM) = (g i • v i).split.1 a y
        rw [Packet.split_smul]
        change 0 = g i • Clock.mean (v i a) y
        rw [mean, Pi.zero_apply, smul_zero]
      · rw [wave, one_smul, linear_seats.map_smul]
        exact sing i (a,θ,y) hl t
    have h := r.serve r.cup_zero r.cup_zero hv w (p := p)
      (glaze _ hx a t) (Eventually.of_forall fun _ => .zero _) like
    rw [ys,fs] at h
    have ph (J : Finset σ) : KC.phase ((∑ i ∈ J, ζ i)*t) = ∏ i ∈ J, g i := by
      induction J using Finset.induction_on with
      | empty => simp
      | insert _ _ hn ih => rw [Finset.sum_insert hn, Finset.prod_insert hn,
          add_mul, KC.phase_add, ih]
    have ear {f} (h : p.Snap x f ((∏ i ∈ I, g i) • f)) : Ear (a,θ,x) t f := by
      intro l hl
      replace h := h _ hl
      rw [wave, one_smul, linear_seats.map_smul] at h
      rw [ph]
      exact h
    exact ⟨ear h.1,ear h.2⟩
  · have h := r.toast_out late r.cup_zero hv cv hi (x := x) (fun w => hx w.1)
    have ear {f} (off : AtCart x f 0) : Ear (a,θ,x) t f := by
      intro l _
      rw [north, off.seats, off.seats, seats_zero]
      simp
    exact ⟨ear h.1,ear h.2⟩

end Roost

end

/-! ## Mint -/

def ink (j : ℕ) : Label m →ₗ[K] Label m :=
  LinearMap.inl K _ _ ∘ₗ (Code.mint (hot j)).comp (LinearMap.fst K _ _)

theorem ink_color (j : ℕ) (u : Packet m) (x : Code m K) :
    Color (ink j) (x,0) u ↔ HasMint j u x :=
  ⟨fun h _ _ hl n => congrArg Prod.fst (h hl n),fun h _ _ hl n => Prod.ext (h hl n) rfl⟩

variable {s : Show o.toJar}

omit [Socket] in
private theorem speak_channel (g : s.Grammar) {d l r} (a : s.Admits d l)
    (eq : channel l.1 = .ray r) :
    ∃ k, s.Speaks d k ∧ l.1 = k.code ∧ r = k.r := by
  rw [channel] at eq
  split at eq
  · cases eq
  rename_i ne
  split at eq <;> cases eq
  rename_i single
  obtain ⟨_,_,_,v⟩ := a.entry ne
  obtain ⟨rfl,w,p⟩ := g.single v single
  exact ⟨_,p,w.symm,rfl⟩

theorem Landing.meter [Wire] (g : Landing o e) (n : ℕ) : Meter o e n (ink n) where
  stale {d l} a h := by
    refine Prod.ext (show Code.mint _ l.1 = 0 from ?_) rfl
    rcases h with h | ⟨_,eq,old⟩
    · change channel l.1 = _ at h
      rw [channel] at h
      split at h
      · rename_i z; rw [z,map_zero]
      split at h <;> cases h
    obtain ⟨_,_,e',rfl⟩ := speak_channel (g.auth.admission g.valid.sound).grammar a eq
    rw [e']
    exact old_mint _ (not_le.mpr old)
  hot {d l} a h z := by
    obtain ⟨_,eq,fr⟩ := h
    obtain ⟨_,p,e',rfl⟩ := speak_channel (g.auth.admission g.valid.sound).grammar a eq
    have v : Code.mint (hot n) l.1 = 0 := congrArg Prod.fst z
    rw [e'] at v
    exact Wire.law.mint_ne (hot_line _) fr p.visible p.ne (congrArg Prod.fst v)

local notation "ret" => Ret.mac none

private theorem blank_paint {c : Label m →ₗ[K] Label m} {w} :
    Color c w 0 := Routed.zero (ok := fun _ l => c l = w)

variable {σ : Type} [Finite σ] {u : Packet b.page} {v : σ → Packet b.page}

omit [Socket] [Finite σ] in
private theorem ticketRet_on {t} {v' : σ → Packet b.page} {I : Finset σ}
    (h : ∀ i ∈ I, v i = v' i) :
    ticketRet o t u v I = ticketRet o t u v' I :=
  funext fun _ => funext fun _ => funext fun _ =>
    Butterfly.variation_congr_dir _ _ (fun i hi => congrArg Packet.split (h i hi))

namespace Bay
variable (g : Bay o e)
include g

private theorem paint {I} (hu : Kindling b (o.hearth e) u)
    (hv : ∀ i, MetB (o.hearth e) (v i))
    (mu : HasMint e.j u 0) {z : σ → Code b.page K}
    (mv : ∀ i ∈ I, HasMint e.j (v i) (z i)) :
    Dyed o (ink e.j) (∑ i ∈ I, z i, 0) (toast o u v I) (ticketJet o u v I) := by
  let w i := if i ∈ I then v i else 0
  have eq : ∀ i ∈ I, v i = w i := fun _ hi => (ite_eq_left hi).symm
  have sc : (∑ i ∈ I, z i, 0) = (∑ i ∈ I, ((z i, 0) : Label b.page)) :=
    Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  rw [toast, ticketJet, mold_on _ _ _ eq, ticketRet_on eq, sc]
  refine g.dye_slots (by simp) hu ((ink_color ..).mpr mu) ?_ ?_ I
  · intro i
    unfold w
    split
    · exact hv i
    · exact g.mac.zero.metB
  · intro i
    unfold w
    split
    · exact (ink_color ..).mpr (mv i ‹_›)
    · exact blank_paint

theorem photo_mint {I} (hu : Kindling b (o.hearth e) u)
    (hv : ∀ i, MetB (o.hearth e) (v i))
    (mu : HasMint e.j u 0) (z : σ → Code b.page K)
    (mv : ∀ i ∈ I, HasMint e.j (v i) (z i)) :
    HasMint e.j (photo o u v I) (∑ i ∈ I, z i) := by
  have a := (ink_color ..).mp (g.paint hu hv mu mv).F
  rw [photo]
  split
  · exact a
  · rename_i en
    have b₀ := (ink_color ..).mp (g.paint g.mac.zero hv
      ((ink_color ..).mp blank_paint) mv).F
    rw [Finset.not_nonempty_iff_eq_empty] at en
    subst I
    simp only [toast, mold_empty] at a b₀
    rw [stress, sub_eq_add_neg, ← neg_one_smul KC]
    exact Routed.add a (Routed.smul b₀ _)

theorem billow_mint {I} (hu : Kindling b (o.hearth e) u)
    (hv : ∀ i, MetB (o.hearth e) (v i))
    {p a} (hp : Walk b p) (n : billow o u v I a p ≠ 0)
    (mu : HasMint e.j u 0) (z : σ → Code b.page K)
    (mv : ∀ i ∈ I, HasMint e.j (v i) (z i)) :
    Code.mint (hot e.j) 0 = ∑ i ∈ I, z i := by
  rw [map_zero]
  rcases I.eq_empty_or_nonempty with rfl | he
  · rw [Finset.sum_empty]
  by_contra nz
  have h := (g.paint hu hv mu mv).ticket (fun z => nz (congrArg Prod.fst z.symm))
  apply n
  rw [billow, ite_eq_left he, feeZ_congr (G := 0) hp (fun _ w => h a w), feeZ_zero]
  rfl

end Bay

/-- Color flows through the retained buzz channel. Thus a single
color test suffices to treat pilot waves too. -/
theorem Cast.paint [FourierTheory] [IntegrationTheory] [GraftTheory] [Axis.Theory]
    (p : Cast o s) (h : (o.house s .warm).Wave u) {c w}
    (col : Color c w u) (t) : Color c w (buzz o.rig t u) := by
  have film := Foundry.slot_regular (p.cast_has h t)
  rintro ⟨a,θ,x⟩ l hl n
  by_contra hn
  refine n ((seat_zero_iff film.width.lifts film.loop l).mpr (fun η hi => ?_) θ)
  have hk : CartInt (enc l.1 l.2 η) :=
    cartInt_enc.mpr ⟨(cartInt_prod.mp hl).1,(cartInt_prod.mp hl).2,hi⟩
  have z : Clock.mode (u a) (enc l.1 l.2 η) = 0 := by
    by_contra hi
    obtain ⟨_,n⟩ := p.origin_mode h.has hk hi
    simp only [brand, eh_enc, gh_enc, Prod.mk.eta] at n
    exact hn (col hl n)
  change Clock.mode (buzz o.rig t u a) _ _ = _
  rw [buzz, p.safe.mode_buzz _ (p.basic h a) hk, z,
    ((p.safe.buzz t).linear _ hk).map_zero]
  rfl

/-! ## Pulses of a single stem -/

section

variable {k : Stem o.a} {w : Spark}
local notation "day" => e.showing o.toJar
local notation "key" => (Pi.single k w : Kick o.a)
local notation "spark" => o.seed key
local notation "P" => foam o e.j u key

omit [Socket] in
private theorem has_key {l : Stem o.a} (n : key l ≠ 0) : l = k :=
  by_contra fun ne => n (Pi.single_eq_of_ne ne _)

namespace Bay
variable (g : Bay o e) (h : Prompt o e k w)
include g h

theorem key_path {d l} (hl : CartInt l) (n : Packet.seats spark d l ≠ 0) :
    (day).Speaks d k ∧ l = k.word := by
  obtain ⟨_,ne,v,rfl⟩ := g.speaks h.contract hl n
  exact has_key ne ▸ ⟨v,rfl⟩

theorem key_shift {d l} (hl : CartInt l) (n : Packet.seats spark d l ≠ 0) (t : K) :
    Packet.seats spark (north d t) l =
      KC.phase (coin o d.2.2 k.code * t) • Packet.seats spark d l := by
  obtain ⟨v,rfl⟩ := g.key_path h hl n
  have r := g.read v
  rw [coin, channel, ite_eq_right r.ne, ite_eq_left r.single]
  exact (g.auth.debut g.valid h.contract).shift _ _ t hl

theorem trim_pulse (star : e.stage = .cut → k.r.node.kind = .star) :
    Drafted o e spark :=
  g.oar.seed h.contract fun _ n => (has_key n).symm ▸ ⟨h.fresh,star⟩

theorem pilot (star : e.stage = .cut → k.r.node.kind = .star) :
    Skiff o e (foam o e.j 0 key) :=
  let law := g.kettle.foam g.launch.zero e.j
  ⟨law.wave h.contract,(law.fuel h.contract).bd,
    g.oar.primary g.launch.zero (g.kettle.seed.fuel h.contract) .zero (g.trim_pulse h star)⟩

theorem primary_has (hu : Kindling b (o.hearth e) u) : (o.hearth e).Has P :=
  ((g.kettle.foam hu e.j).wave h.contract).has

theorem primary_keen [VentTheory] [ButterflyTheory] {x}
    (hu : Kindling b (o.hearth e) u)
    (B : Brazier o day (.mac (some e.j)))
    (tile : x.Tile day .bare) (rail : x.Rail day (.mac (some e.j)) Set.univ)
    (ku : Keen x u) (ks : Keen x spark) :
    Keen x P :=
  B.wave_buzz tile (B.grade tile rail hu (fun _ : Unit => g.kettle.seed.fuel h.contract)
    ku (fun _ _ => ks)).y

variable [FourierTheory] [IntegrationTheory] [GraftTheory] [Axis.Theory]

theorem primary_color (hu : Kindling b (o.hearth e) u) {c} (cu : Color c 0 u) :
    Color c (c k.word) P :=
  let m := g.kettle.seed.fuel h.contract
  g.cast.paint (g.launch.heel_wave hu m) (g.dye_one hu cu m
    (fun _ _ hl n => congrArg c (g.key_path h hl n).2) _).y _

theorem primary_mint (hu : Kindling b (o.hearth e) u) (mu : HasMint e.j u 0) :
    HasMint e.j P (Code.mint (hot e.j) k.code) :=
  (ink_color ..).mp (g.primary_color h hu ((ink_color ..).mpr mu))

theorem pilot_word :
    Routed (fun _ l => l = k.word) (foam o e.j 0 key) :=
  g.primary_color h (c := LinearMap.id) g.launch.zero blank_paint

end Bay

variable [Wire] [FourierTheory] [IntegrationTheory] [GenericTheory]
  [BoilerTheory] [Axis.Theory] [GraftTheory] [ClockTheory]

theorem Retreat.sparkback (r : Retreat o e) (h : Prompt o e k w)
    (hu : Elder o e u) (eu : keep (.host e.j) u = u) :
    Reprise o e u spark :=
  r.release (r.meter _) hu eu
    (r.seed h.contract (fun _ n => (has_key n).symm ▸ h.fresh))

omit [Finite σ] in
theorem Bay.pilot_return [RawTheory] (g : Bay o e)
    (retreat : e.stage = .late → Retreat o e) (h : Prompt o e k w)
    (star : e.stage = .cut → k.r.node.kind = .star)
    {i} (eq : v i = foam o e.j 0 key) :
    let y := mold o.rig ret 0 v {i}
    (o.hearth e).Feedback (o.rig.furnace (.mac (some e.j))) spark y.y y.F := by
  rw [mold_single eq]
  change (o.hearth e).Feedback _ _ (heel o ret _ _) (toe o ret _ _)
  rcases g.stage with cut | late
  · obtain ⟨hy,hF⟩ := g.cut_rise cut h.contract (g.trim_pulse h star)
    rw [← hy, ← hF]
    exact shot_feedback g.launch g.launch.zero (g.kettle.seed.fuel h.contract) (g.seed_wave h.contract)
  · have r := retreat late
    exact (r.sparkback h r.zero (keep_zero _)).feedback

end

/-! ## Optical fees

Two uses of plain (nonlinear) fee localization through the actual solves:

* a gate implies sky z-invariance;
* agreement on a spacetime germ implies agreement at a sky.

Extract mixed coefficients only after going through the axial
jet construction (nonlinear), and read the fee by sky
averaging.
-/

section

open Microwave

omit [Socket] [Size] in
theorem Pan.read_fee {A : AirJet b.page} (pan : Pan b A) {p} (hp : Walk b p) (v) :
    feeZ b (restJet A) v p =
      A (Sky.rest v) p -
        ∫ᶻ z, A (Sky.rest v + Pi.single 1 (zstep b*z*b.ann.pocketUnit/3)) p ∂unitZ := by
  rw [feeZ_eq]
  refine congrArg (_ - ·) (integralZ_congr fun z _ => ?_)
  rw [restJet, ← pan.slide hp, zero_mul, zero_mul]
  have e (t) : (![0,t,0] : Air) = Pi.single 1 t := by
    ext i
    fin_cases i <;> simp
  rw [e]

omit [Socket] [Size] in
theorem Pan.zero_fee {A : AirJet b.page} (pan : Pan b A) {p} (hp : Walk b p)
    (e : ∀ a t, A (a + Pi.single 1 t) p = A a p) (v) :
    feeZ b (restJet A) v p = 0 := by
  simp only [pan.read_fee hp, e, unitZ_const, sub_self]

omit [Socket] [Size] in
theorem Pan.fee_eq {A A' : AirJet b.page} (pan : Pan b A) (pan' : Pan b A') {p} (hp : Walk b p)
    (e : ∀ a, A a p = A' a p) (v) :
    feeZ b (restJet A) v p = feeZ b (restJet A') v p := by
  simp only [pan.read_fee hp, pan'.read_fee hp, e]

end

open Butterfly Filter
open Roost (draw)

section

def LitRay (o : Office b) (s : Show o.toJar) : Prop :=
  ∀ {g k}, g.Tile s .bare → (o.tent s .warm g).Paid (o.rig.furnace ret) .bare k →
    ∀ ⦃z⦄, z ∈ o.oracle.Ω → z.1 ∈ g.focus →
    ∀ a t, (draw o k).J (a + Pi.single 1 t) z = (draw o k).J a z

def Thimble (o : Office b) (s : Show o.toJar) : Prop :=
  ∀ {k k'}, (o.house s .warm).Paid (o.rig.furnace ret) .bare k →
    (o.house s .warm).Paid (o.rig.furnace ret) .bare k' →
    ∀ {D : Set K4}, WideZ D →
    (∀ x ∈ D, (∀ a, k.1 a x = k'.1 a x) ∧ AtCart x k.2 k'.2) →
    ∀ ⦃z⦄, z ∈ o.oracle.Ω → z.1 ∈ D →
    ∀ a, (draw o k).J a z = (draw o k').J a z

variable {u' : Packet b.page} {v' : σ → Packet b.page} {I : Finset σ}

omit [Socket] in
private theorem eye_eq (Q : QuiverLaw o) {p a a'} (hp : Walk b p)
    (h : ∀ᶠ z in nhdsZ 0, ∀ r ∈ o.oracle.Ω, r.1 = b.ann.pocketChart p →
      (draw o (tin o u v z)).J a r = (draw o (tin o u' v' z)).J a' r) :
    eyeRet o ret u v I a p = eyeRet o ret u' v' I a' p := by
  funext i
  rw [eyeRet, eyeRet, variation_eq_mixed, variation_eq_mixed]
  exact mixed_congr (h.mono fun _ he => congrFun (Q.congr hp he) i) _

variable [Axis.Theory]

omit [Socket] in
private theorem tin_ev {h : Hearth (Fin (G.dim b.page))}
    (lit : h.Lit (o.rig.furnace ret) .bare)
    (paid : h.Paid (o.rig.furnace ret) .bare (u.spill o.oracle.venue))
    (wild : ∀ i, h.Wild (v i).split) :
    ∀ᶠ z in nhdsZ 0, h.Paid (o.rig.furnace ret) .bare (tin o u v z) := by
  obtain ⟨p,hp⟩ := (lit.scale_all wild).exists
  filter_upwards [disc_mem_nhdsZ p] with _ hz
  exact lit.paid_disc paid hp hz

structure Paddle (o : Office b) (s : Show o.toJar) (f : Packet b.page) : Prop where
  fuel : MetB (o.house s .warm) f
  move : b.Moving f

structure Oarsman (o : Office b) (s : Show o.toJar) (f : Packet b.page) : Prop where
  kindling : Kindling b (o.house s .warm) f
  move : b.Moving f

variable (T : Thermal o s .warm ret)
include T

omit [Axis.Theory] in
private theorem pan (hu : Oarsman o s u) (hv : ∀ i, Paddle o s (v i)) :
    Pan b (eyeRet o ret u v I) :=
  (T.mold hu.kindling (fun i => (hv i).fuel) _).pan hu.move (fun i => (hv i).move)

theorem LitRay.vanish [VentTheory] (glow : LitRay o s) (B : Brazier o s ret)
    (hu : Oarsman o s u) (hv : ∀ i, Paddle o s (v i))
    {g} (tile : g.Tile s .bare)
    (ku : Keen g u) (kv : ∀ i ∈ I, Keen g (v i)) {p} (hp : Walk b p)
    (hx : b.ann.pocketChart p ∈ g.focus) (a) :
    feeZ b (ticketJet o u v I) a p = 0 := by
  change feeZ b (restJet (eyeRet o ret u v I)) a p = _
  refine (pan T hu hv).zero_fee hp (fun c t => ?_) _
  let w i := if i ∈ I then v i else 0
  have clip : eyeRet o ret u v I = eyeRet o ret u w I :=
    funext fun _ => funext fun _ => funext fun _ =>
      variation_congr_dir _ _ (fun _ hi => congrArg Packet.split (ite_eq_left hi).symm)
  rw [clip]
  have lit : (o.tent s .warm g).Lit (o.rig.furnace ret) .bare :=
    VentTheory.lit B.hot.sound ((B.corner tile).place (by simp) Gate.Rail.mac_none)
  have wild (i) : (o.tent s .warm g).Wild (w i).split := by
    unfold w
    split
    · exact B.tent_wild tile (hv i).fuel (kv i ‹_›)
    · rw [Packet.split_zero]
      exact lit.wild_zero
  apply eye_eq T.quiver hp
  filter_upwards [tin_ev lit (B.tent_paid tile hu.kindling ku) wild] with _ paid
  exact fun _ hz ex => glow tile paid hz (ex.symm ▸ hx) _ _

omit [Axis.Theory] [Finite σ] in
theorem billow_fee {p} (hp : Walk b p) (a) :
    billow o u v I a p = feeZ b (ticketJet o u v I) a p := by
  rw [billow]
  split
  · rfl
  · rename_i n
    rw [Finset.not_nonempty_iff_eq_empty] at n
    rw [n, ticketJet, ticketRet_empty]
    refine feeZ_congr hp fun _ h => ?_
    rw [Pi.sub_apply, Pi.sub_apply, T.ticket_nominal h, sub_zero]
    rfl

private theorem tin_house (hu : Oarsman o s u) (hv : ∀ i, Paddle o s (v i)) :
    ∀ᶠ z in nhdsZ 0, (o.house s .warm).Paid (o.rig.furnace ret) .bare (tin o u v z) :=
  tin_ev T.lit (T.paid hu.kindling) (fun i => T.wild (hv i).fuel)

theorem Thimble.fee [FourierTheory] (pin : Thimble o s)
    (hu : Oarsman o s u) (hu' : Oarsman o s u')
    (hv : ∀ i, Paddle o s (v i)) (hv' : ∀ i, Paddle o s (v' i))
    {p} (hp : Walk b p)
    (eu : ByCart (b.ann.pocketChart p) u u')
    (ev : ∀ i, ByCart (b.ann.pocketChart p) (v i) (v' i)) (a) :
    feeZ b (ticketJet o u v I) a p = feeZ b (ticketJet o u' v' I) a p := by
  obtain ⟨r,e⟩ := eventually_nhdsZ_iff.mp (eu.and (eventually_all.mpr ev))
  have wide : WideZ {x | Price r (x-b.ann.pocketChart p)} :=
    ⟨r, fun x hx y hy => by simpa using! (High.price hy).add hx⟩
  refine (pan T hu hv).fee_eq (pan T hu' hv') hp (fun _ => eye_eq T.quiver hp ?_) _
  filter_upwards [tin_house T hu hv, tin_house T hu' hv'] with z paid paid'
  intro i hi he
  refine pin paid paid' wide ?_ hi (by simp only [Set.mem_ofPred_eq,he,sub_self]; exact .zero) _
  intro x hx
  obtain ⟨e₀,e₁⟩ := e x hx
  have agree (a θ) : (Facet.flat a θ).Agree x (tin o u v z) (tin o u' v' z) :=
    ((e₀.like a θ).spill (album hu.kindling.met.has) (album hu'.kindling.met.has) rfl).affine
      (fun i => ((e₁ i).like a θ).agree (album (hv i).fuel.met.has) (album (hv' i).fuel.met.has)) z
  refine ⟨fun a => (agree a 0).1, fun a w => ?_⟩
  obtain ⟨⟨l,θ⟩,rfl⟩ := pack.surjective w
  simpa only [Facet.flat,add_zero] using! (agree a θ).2 l

end

/-! ## Assembling pressure laws -/

theorem Elder.oarsman (h : Elder o e u) : Oarsman o (e.showing o.toJar) u :=
  ⟨h.kindling,h.cabin.move⟩

theorem Retreat.paddle (r : Retreat o e) (h : Rover o e u) : Paddle o (e.showing o.toJar) u :=
  ⟨r.fuel h,h.cabin.move⟩

theorem Shelf.bridge
    [Wire] [VentTheory] [ButterflyTheory] [BoilerTheory] [Axis.Theory]
    [GraftTheory] [ClockTheory] [FourierTheory] [GenericTheory] [IntegrationTheory]
    {j} (g : Shelf o j) (pin : Thimble o ((Age.wage j true).showing o.toJar)) :
    Bridge o j where
  raw := g.raw
  paid := g.paid
  bill := g.bill
  germ hp hu hu' eu a := by
    have h := pin.fee g.mac hu.elder.oarsman hu'.elder.oarsman
      (fun _ : Unit => g.paddle hu.rover) (fun _ => g.paddle hu'.rover) hp eu (fun _ => eu)
      (I := ∅) a
    rw [ticketJet, ticketJet, ticketRet_empty, ticketRet_empty] at h
    exact h
  germL hp hu hu' hv hv' eu ev :=
    pin.fee g.mac hu.elder.oarsman hu'.elder.oarsman (fun _ => g.paddle hv.rover)
      (fun _ => g.paddle hv'.rover) hp eu (fun _ => ev)
  choke hu hv h := g.choke hu hv h
  parity := g.crossbar (g.meter _)
  still := g.still
  calm := g.calm
  seed := g.seed
  release hu eu hv := (g.release (g.meter _) hu.elder eu hv).ripcord g.toRetreat
  zero := g.vacant
  floor h := h.captain.floor
  cap h := h.captain
  split hu hv := g.split hu hv

/-! ## Piloting -/

theorem Retreat.fresh_skiff (r : Retreat o e) (h : Chalet o e (.fresh e.j) u) : Skiff o e u :=
  ⟨r.fresh_wave base_not_fresh h,(r.fuel h.rover).bd,r.low h.rover⟩

namespace Bay
variable (g : Bay o e)
include g

theorem fuel (h : Skiff o e u) : MetB (o.hearth e) u := ⟨g.mac.wave_met h.wave,h.bd⟩

theorem sip (h : Skiff o e u) : Sip o e u := ⟨g.fuel h,h.low⟩

theorem afloat
    [VentTheory] [ButterflyTheory] [Axis.Theory] [FourierTheory] [GraftTheory] [ClockTheory]
    (retreat : e.stage = .late → Retreat o e) (glaze : Roost.Glaze o)
    (hv : ∀ i, Skiff o e (v i)) {I} (hi : Finset.Nonempty I)
    (fee : (∀ i, b.Moving (v i)) → ∀ {p a}, Walk b p → billow o 0 v I a p ≠ 0 →
      ∃ d : PixelSite, d.2.2 = b.ann.pocketChart p ∧ Flash o e 0 v I d 0) :
    Afloat o e v I where
  support hl n _ hi := g.roost.spoke g.roost.cup_zero (fun i => g.sip (hv i))
    hl n hi ((hv _).wave.mean _)
  fee move hp n := fee move hp (by rwa [billow, ite_eq_left hi])
  mute many only := by
    have h := g.mac.feedback_many g.mac.zero (fun i => g.fuel (hv i)) many
    exact g.cast.mute h.wave (((g.mac.buzzer _).lock h).trans
      (g.mac.buzzer _).linear.map_zero) only
  cabin late cv :=
    let r := retreat late
    let h := r.retreat r.zero (fun i => ⟨cv i,(g.fuel (hv i)).met⟩) hi
    ⟨h.1.cabin,h.2⟩
  chord late cv sing :=
    let fuel := fun i => g.fuel (hv i)
    g.roost.chord glaze late (fun i => g.sip (hv i)) cv (fun i => (hv i).wave.mean) sing hi
      fun _ => ⟨fun i => ⟨(fuel i).smul g.mac.stable _, (hv i).low.smul _⟩,
        g.mac.y.rescale g.mac.zero fuel .., g.mac.F.rescale g.mac.zero fuel ..⟩

end Bay

namespace Retreat

variable [VentTheory] [ButterflyTheory] [Axis.Theory] [FourierTheory]
variable (r : Retreat o e) (p : Fuse.Probe o e u v) {I : Finset σ}
include r p

theorem probe : Cabin o e (photo o u v I) := by
  rw [photo]
  split
  · exact (r.retreat p.cap.elder (fun i => (p.dirs i).rover) ‹_›).2
  · exact r.stress p.cap.elder

theorem hear (glaze : Roost.Glaze o)
    {d L} (hx : b.Lit d.2.2) (h : Hearing u v I d L) {l} (hl : CartInt l) (t : K) :
    (photo o u v I).seats (north d t) l =
      KC.phase (L l.1 * t) • (photo o u v I).seats d l := by
  have mean (i) := fresh_mean r.latch (p.dirs i).cabin (p.dirs i).kin
  exact r.roost.photo_hears glaze (r.hotCup p.cap.elder)
    (fun i => r.hotSip (p.dirs i).rover) (p.cap.quietCore r.latch)
    (fun _ _ _ => by rw [mean,mean]) h hx hl t

end Retreat

/-! ## At pilot on a pure sample -/

theorem nugget [ButterflyTheory]
    {p : Sample b.page σ} {w : σ → Label b.page}
    (ht : p.t ≠ .full) (T : Thermal o s .warm p.t) (dye : Dye o s)
    (wave : ∀ a, (o.house s .warm).Wave (p.seed a))
    (bd : ∀ a, ∃ r, Price r (p.seed a)) (wi : ∀ a, CartInt (w a))
    (col : ∀ a, Color LinearMap.id (w a) (p.seed a)) :
    Ore.Nugget o s p w := by
  have m a := T.wave_met (wave a)
  have fuel a : MetB _ _ := ⟨m a,bd a⟩
  have paint := dye.color Season.warm_valid ht T.zero.met T.zero.price m bd blank_paint col
  have prod := T.mold T.zero fuel
  choose r hr using bd
  refine {
    glass := ?_
    dc := by rw [Sample.grit,mold_empty,T.nominal.y]
    cart := wi
    met := fun _ => ⟨(prod _).met.symm,⟨_, T.y.price_j T.zero m hr _⟩,fun hl => (paint _).y hl⟩
    den := fun _ => ⟨(prod _).symm,⟨_, T.F.price_j T.zero m hr _⟩,fun hl => (paint _).F hl⟩
    fee := ?_
  }
  · have g := T.lit.glass (T.paid T.zero) (fun a => T.wild (fuel a))
    change Butterfly.Glass _ _ _ (p.grit o.rig) at g
    simp only [Packet.spill,Packet.split_zero,Prod.fst_zero,add_zero,
      Prod.snd_zero, split_of_wave (wave _)] at g
    exact g
  · rintro _ _ _ (⟨a,rfl,rfl⟩|⟨many,rfl⟩)
    · rw [Sample.grit,mold_single rfl]
      exact shot_feedback T T.zero (fuel a) (wave a)
    · exact T.feedback_many T.zero fuel many

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
