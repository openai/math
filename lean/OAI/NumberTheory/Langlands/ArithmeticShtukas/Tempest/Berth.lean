module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Funding
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Activation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Gear.Pays.Air
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YawlPremiere
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala.Echo
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Motion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Up
public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career.Fundamentals
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Chamber
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Halyard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.GProgram
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala

/-!
# Clip credentials at era stations

* `Berth`: At the station and given an era crew, for any
  orientation/aperture. Reserve movies; enter the Career.
* `Berth.joint`: Choose **any** sponsor (paid donor foreign to
  the finite horizon) and year-indexed clip, or two such. Government
  accredits both appointments. Thus a scoring receipt for one
  appointment will do for any other.
* `Berth.acquire`: Take an Earth lift to a sponsor. Land on an
  actual episode station and pull back its playing score. Escrow
  against a witness appointment: a clip traversed, up to reindex,
  by that trajectory.
* `Dispatch.raised`: Thus successful recipe-choice (`Halyard`),
  at **every** station and for the **same** year-independent clip
  (at sponsor donor and standard multiplier). In particular at V,
  acquisition through the sponsor's standard billing journey itself.
* `Dispatch.floats`: At V, sample the direct lift; soundcheck at
  the station and a.e. row. Assemble motion and sampling.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections
open LatticeModifications Supply Costume _root_.Filter
open scoped Ac

open VHS Stereo Emission Rush Cabaret Cuisine
open VHS.Pact (career)

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {W : Hanger g} {D : Daylight g.setup} {b : Spark g} {e : Gear g}
  {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
  {c : Cumulus W S h hs} {I J : Type} {U : UFrame I} {V : UFrame J}
  {d : Donor W.T.K} {hd : d.p ∉ g.S₀} {off : d.p ∉ S}

abbrev nails (b : Spark g) (ι : Bool) (a : ℚ) : Pins :=
  ⟨(side b ι).hub, (side b (!ι)).hub, a⟩

structure Rig (D : Daylight g.setup) (c : Cumulus W S h hs) : Prop where
  gala : Gig.Gala W.toPalace D
  gov : GovernsG D W.toPallas
  light : c.Light
  up : GUp (W.G S (h.next hs)) (W.bg.fuel g.setup) (h.next hs)
  inlet : W.Inlet
  strong (d : Donor W.T.K) : d.p ∉ g.S₀ → g.setup.Strong d.p
  tempo : Rush.tempo.Valid
  vacuum : Vacuum.VacuumKit
  ticket : TicketKit

abbrev billet [(W.T.levelLock S).CanFold] (_c : Cumulus W S h hs)
    (b : Spark g) {d : Donor W.T.K}
    (hd : d.p ∉ g.S₀) (off : d.p ∉ S)
    (f : Screening d.p (h.next hs).Packet I) :
    CardG W.toPallas S (h.next hs) I :=
  ⟨d, hd, off, (Anchor.Cradle.of _ (g.slotNest_ready _)).ref, speed b,
    clip W.toPallas b hd off (py h hs) f⟩

abbrev committee [(W.T.levelLock S).CanFold] (c : Cumulus W S h hs)
    (b : Spark g) {d : Donor W.T.K}
    (hd : d.p ∉ g.S₀) (off : d.p ∉ S)
    (f : Screening d.p (h.next hs).Packet I)
    (ι : Bool) (a : ℚ) :=
  ((billet c b hd off f).plan (nails b ι a)).meeting

structure Berth (D : Daylight g.setup) (c : Cumulus W S h hs)
    (b : Spark g) (e : Gear g)
    (x : Craft W S (h.next hs)) (_u : I → x.View)
    (A : Deck U) (m) (_ι : Bool) (a : ℚ) : Prop extends Rig D c where
  ready : e.Ready b
  crew : c.d.Crew x
  here : Here b (W.G S (h.next hs)) A m
  pos : 0 < a

namespace Berth

variable {x : Craft W S (h.next hs)} {u : I → x.View}
  {A : Deck U} {m : ((W.G S (h.next hs)).script.theme I).Records}
  {ι : Bool} {a : ℚ}
variable (p : Berth D c b e x u A m ι a)
include p

lemma reserve :
    Choreo.Reserve (career b ι U x u m) (x.buttons W.shop u) (sequence g)
      (strait b ι e.t a) (strait b ι e.t a) := by
  have := p.gala.stage
  have := p.vacuum
  have r := strait_sound b ι (one_pos.trans p.ready.ordered.g_large) p.pos
  refine ⟨rfl, ?_, r, r, .refl _⟩
  have light := p.light.lights U p.crew u
  have short := p.ready.zone.short
  exact Tide.Ready.of_sunlit p.light.register.on
    (fun _ => (p.light.register.key _ p.crew).shiny.toReady)
    ((light.dawn short (sub_union b false)).age p.here.under)
    (light.day short (sub_union b false) p.here.under) p.here.ok (xy_good ..)
    (p.here.covers (visible_xy ..))

lemma runs : (career b ι U x u m).Runs :=
  Career.runs _ p.here.ci p.gala.ready
    (.of_forall fun _ => p.light.register.key _ p.crew) p.reserve.ready.xy

variable [(W.T.levelLock S).CanFold] {f : Screening d.p (h.next hs).Packet I}

lemma starts (s : e.Pays b W.toPallas D hd) (hf : f.Active U (py h hs)) (off : d.p ∉ S) :
    StartsG D (nails b ι a) (appointmentRamp b b.union) A.epoch (career b ι U x u m)
      (strait b ι e.t a).Wide (billet c b hd off f) (charge b ι a) := by
  have short := p.ready.zone.short
  refine ⟨clip_lane _ _ _ _ _ p.inlet short hf (union_ne b), ?_, ?_⟩
  · rintro _ (rfl | rfl) <;> exact tendsto_const_nhds
  · let t := e.tune b W.toPallas hd ι
    let r := clip W.toPallas b hd off (py h hs) f
    have sky := s.log ι off hf
    have check : Gig.Checkout D (t.dial a) A b.union (fun _ => duty b) (Gig.pitch U r) r.site
        (still b (W.scope d hd)) 1 :=
      ⟨sky.approval p.pos, sky.speed_lower, sky.sub, one_pos,
        s.cordial off hf _⟩
    rw [← e.price_charge b W.toPallas hd]
    refine (p.gala.agency.fund (K := career b ι U x u m) (p.strong _ hd)
      check p.here.under (p.here.covers (visible_xy ..)) ?_ p.here.ok rfl).mono ?_
    · exact p.up.scale U (appointmentRamp b b.union)
    · exact fun q h => ((t.high_wide_iff sky.pair a q).mp h).2

variable {d' : Donor W.T.K} {hd' : d'.p ∉ g.S₀} {f' : Screening d'.p (h.next hs).Packet I}

lemma joint (s : e.Pays b W.toPallas D hd) (hf : f.Active U (py h hs)) (off : d.p ∉ S)
    (s' : e.Pays b W.toPallas D hd') (hf' : f'.Active U (py h hs)) (off' : d'.p ∉ S) :
    Joint (career b ι U x u m)
      (committee c b hd off f ι a) (committee c b hd' off' f' ι a)
      (strait b ι e.t a).Wide (charge b ι a) (charge b ι a) :=
  p.gov (x := appointmentRamp b b.union) (a := billet c b hd off f)
    (a' := billet c b hd' off' f') (b := nails b ι a) p.light.covers
    (visible_xy b ι).sub (sub_union b ι (side b ι).hub_mem)
    (sub_union b (!ι) (side b (!ι)).hub_mem) p.runs
    (p.starts s hf off) (p.starts s' hf' off')

lemma broker (s : e.Pays b W.toPallas D hd) (hf : f.Active U (py h hs)) (off : d.p ∉ S) :
    (career b ι U x u m).Broker (committee c b hd off f ι a)
      (strait b ι e.t a).Wide (charge b ι a) :=
  let j := p.joint s hf off s hf off
  ⟨p.runs, j.1, j.2.2.1.collects⟩

omit p in
abbrev Ticket (c : Cumulus W S h hs) (b : Spark g) (e : Gear g)
    (U : UFrame I) (x : Craft W S (h.next hs)) (u : I → x.View)
    (m : ((W.G S (h.next hs)).script.theme I).Records)
    (ι : Bool) (a : ℚ) (hd : d.p ∉ g.S₀) (off : d.p ∉ S)
    (f : Screening d.p (h.next hs).Packet I) :=
  Choreo.Claim (career b ι U x u m) (x.buttons W.shop u) (sequence g)
    (strait b ι e.t a) (strait b ι e.t a) (charge b ι a) (charge b ι a)
    (committee c b hd off f ι a)

lemma transfer (s : e.Pays b W.toPallas D hd) (hf : f.Active U (py h hs))
    (s' : e.Pays b W.toPallas D hd') (hf' : f'.Active U (py h hs)) (off' : d'.p ∉ S)
    {r} (t : Ticket c b e U x u m ι a hd off f r) :
    Ticket c b e U x u m ι a hd' off' f' r :=
  let j := p.joint s hf off s' hf' off'
  t.transfer j.2.2.1 j.2.1

end Berth

/-! ## Earth lift receipts -/

section
variable {x : Craft W S (h.next hs)} {u : I → x.View}
  {A : Deck U} {m : ((W.G S (h.next hs)).script.theme I).Records}
  {ι : Bool} {a : ℚ}
variable {r : U.Branch V} {L : Lift (py h hs) hd x u r}

variable {f : Screening d.p (h.next hs).Packet I}

abbrev Lift.Witness (L : Lift (py h hs) hd x u r)
    (f : Screening d.p (h.next hs).Packet I) :=
  f.Active U (py h hs) ∧ Recorded r L.k L.z f

abbrev hall (W : Hanger g) {d : Donor W.T.K} (hd : d.p ∉ g.S₀)
    (pol : (W.act d hd).Polished) :=
  Gig.hut W.toPalace (W.scope d hd) pol

variable [(W.T.levelLock S).CanFold]

lemma Lift.Landed.has_witness (l : L.Landed off) :
    ∃ f, L.Witness f :=
  ⟨_, l.projects.active, .sweep⟩

namespace Berth
variable (p : Berth D c b e x u A m ι a)
    (s : e.Pays b W.toPallas D hd) (l : L.Landed off)
include p s l

lemma aerial :
    (L.ep b).OnAir D (e.tune b W.toPallas hd ι) :=
  s.onAir ι l.projects p.tempo

lemma whole (pol : (W.act d hd).Polished) :
    (L.ep b).Whole (hall W hd pol) (e.tune b W.toPallas hd ι) a :=
  (p.gala.scala (p.strong d hd) d.eval _ (p.aerial s l) p.pos).primary rfl

variable (w : L.Witness f)
include w

section
variable {pol : (W.act d hd).Polished} {n : _} {v : _}
    (wind : L.Wind (xy b ι).face m n)
    (play : (L.ep b).Low (hall W hd pol) (e.tune b W.toPallas hd ι) a n v)
include wind play

lemma actual (plug : (L.lens b ι m n).Plugged) :
    let K := career b ι U x u m
    let M := committee c b hd off f ι a
    let wide := (strait b ι e.t a).Wide
    Tide.Sails plug wide (K.invoice M) (Choreo.ink (L.target b ι n) v) ∧
      K.Resonates M wide (charge b ι a) (K.invoice M) := by
  have := p.ticket
  have step := l.step wind
  have cast := p.gala.movie.beacon.actual step
    (p.broker s w.1 off) play.engages (L.escrow off b w.2 _)
  exact ⟨cast.1, cast.2 (step.escapes rfl)⟩

lemma crosses {q} (ticket : Berth.Ticket c b e U x u m ι a hd off f q)
    (plug : (L.lens b ι m n).Plugged) :
    Tide.Cross plug (strait b ι e.t a).Wide q v := by
  have := p.gala.solver
  have hit := p.actual s l w wind play plug
  apply ticket.toDraw.lens play.toDraw wind
  exact ticket.resonates.sail (L := L.target b ι n) hit.1

end

lemma acquire : ∃ q, Berth.Ticket c b e U x u m ι a hd off f q := by
  have := p.gala.cable
  have := p.ticket
  have := p.gala.solver
  have short := p.ready.zone.short
  obtain ⟨n, ar⟩ := Lift.arrives l short p.here
  have wind := ar.wind l short p.here (visible_xy b ι)
  have pol : (W.act d hd).Polished := p.gala.pol (p.strong d hd) _
  obtain ⟨_, play⟩ := p.whole s l pol (ar.openHall l short p.here (visible_xy b ι))
  have hit := p.actual s l w wind play (l.step wind).plugged
  refine play.toDraw.pull p.reserve wind ?_ hit.2 hit.1
  intro q _
  rw [one_mul]
  exact congrFun (e.price_charge b W.toPallas hd ι a) q

end Berth

structure Dispatch (D : Daylight g.setup) (c : Cumulus W S h hs)
    (b : Spark g) (e : Gear g) where
  rig : Rig D c
  d₀ : Donor W.T.K
  hd₀ : d₀.p ∉ g.S₀
  off₀ : d₀.p ∉ S
  pay : e.Pays b W.toPallas D hd₀
  ν : Multiplier
  fund : (W.Q d₀ hd₀).Funded (W.bg.fuel g.setup)
  rank : RankQuotients.{0}

namespace Dispatch
variable (z : Dispatch D c b e)

abbrev blind := standard z.d₀.p (px h hs) c.U z.ν

omit [(W.T.levelLock S).CanFold] in
lemma active : (allYears z.blind).Active U (py h hs) :=
  (standard_active ..).blindly U

abbrev ledger : Halyard W S (h.next hs) where
  e := e
  b := b
  meet := committee c b z.hd₀ z.off₀ z.blind

lemma raised : z.ledger.Raised c := by
  refine ⟨z.rig.light, z.pay.toReady, ?_⟩
  intro I U x hx u A m t ι a ha
  have p : Berth D c b e x u A m ι a := ⟨z.rig, z.pay.toReady, hx, t, ha⟩
  have := z.rig.ticket
  have := z.rank
  obtain ⟨_, _, _, _, g, w⟩ := guided (U := U) (v := u) (hd := z.hd₀)
    z.rig.light.toCapsule hx z.off₀ z.ν
  exact p.acquire z.pay (g.lands (z.rig.light.lights _ hx u) z.fund) ⟨z.active, w⟩

lemma receipt (p : Berth D c b e x u A m ι a)
    (s : e.Pays b W.toPallas D hd) (hf : f.Active U (py h hs)) (off : d.p ∉ S) :
    Berth.Ticket c b e U x u m ι a hd off f (z.ledger.score ι a U x u m) :=
  p.transfer (off := z.off₀) z.pay z.active s hf off
    (z.raised.receipt p.crew u p.here ι p.pos)

lemma crosses (p : Berth D c b e x u A m ι a)
    (s : e.Pays b W.toPallas D hd) (l : L.Landed off)
    {pol : (W.act d hd).Polished} {n v}
    (wind : L.Wind (xy b ι).face m n)
    (play : (L.ep b).Low (hall W hd pol) (e.tune b W.toPallas hd ι) a n v)
    (plug : (L.lens b ι m n).Plugged) :
    Tide.Cross plug (strait b ι e.t a).Wide (z.ledger.score ι a U x u m) v :=
  let ⟨_, w⟩ := l.has_witness
  p.crosses s l w wind play (z.receipt p s w.1 off) plug

/-! ## Sampling and motion -/

private lemma soundcheck (p : Berth D c b e x u A m ι a)
    (s : e.Pays b W.toPallas D hd) (l : L.Landed off) {n}
    (ar : L.Arrival b A m n) :
    Gig.Soundcheck W.toPalace D d.eval V L.w (L.terrain b) n
      (e.tune b W.toPallas hd ι) a (strait b ι e.t a).Wide (career b ι U x u m)
      (z.ledger.pact.ink b ι U x u m a) (staged r) (L.crossing off) := by
  have := p.ticket
  have short := p.ready.zone.short
  obtain ⟨_, w⟩ := l.has_witness
  exact {
    face := rfl
    act := ⟨_, _, _, _, p.aerial s l, ar.openHall l short p.here (visible_xy ..)⟩
    step := ⟨_, l.step (ar.wind l short p.here (visible_xy ..))⟩
    reserve := ⟨_, _, L.escrow off b w.2 _, (z.receipt p s w.1 off).resonates⟩
  }

variable {H : Type} {Z : UFrame H} {I' : H → Type} {U' : ∀ i, UFrame (I' i)}
    {π : (Z.bind U').Reindex U} {A' : ∀ i, Deck (U' i)}

private lemma sample (p : Berth D c b e x u A m ι a)
    (s : e.Pays b W.toPallas D hd) (l : L.Landed off)
    {sp : L.Split π} (fit : sp.Fits off)
    (sync : ∀ i, A.Sync (π.piece i) (A' i))
    (row : ∀ i, Here b (W.G S (h.next hs)) (A' i) (m.pull (π.piece i))) :
    Tide.SampleCross π (x.years W.shop u) (xy b ι).face m
      (Tide.Both Z (strait b ι e.t a).Wide) (z.ledger.score ι a U x u m)
      (fun i => z.ledger.score ι a (U' i) x (u ∘ π.piece i) (m.pull (π.piece i))) := by
  have := p.gala.solver
  have := p.gala.coast
  have := p.gala.cable
  have reci i := z.raised.receipt p.crew (u ∘ π.piece i) (row i) ι p.pos
  obtain ⟨n, ar⟩ := Lift.arrives l p.ready.zone.short p.here
  apply (z.raised.receipt p.crew u p.here ι p.pos).toDraw.sample
    (.of_forall fun i => (reci i).ready) (.of_forall fun i => (reci i).active)
  apply p.gala.reverb.sample π sp.ρ (p.strong _ hd) p.pos (fun _ h => h)
    (z.soundcheck p s l ar)
  filter_upwards [fit.arrival sync ar] with i hi
  exact ⟨_, _, z.soundcheck ⟨p.toRig, p.ready, p.crew, row i, p.pos⟩ s (fit.lands i) hi,
    fit.ricochet i⟩

lemma floats : z.ledger.pact.Floats b c.d := by
  have := z.rig.ticket
  have := z.rig.gala.solver
  have k := z.raised
  refine ⟨z.pay.toReady, fun {_} _ {_} hx _ => k.current hx, ?_, ?_, ?_⟩
  · intro I U x hx u A m B n t ι a ha
    obtain ⟨rise, sail⟩ := k.rise_sails (u := u) z.rig.gala.movie hx t ι ha
    exact (k.receipt hx u t.src ι ha).toDraw.rise (k.receipt hx u t.tgt ι ha).toDraw rise sail
  · intro I J U V r x y u v hx hy f ok A m t ι a ha n plug
    exact (k.receipt hx u t ι ha).toDraw.lens
      (k.receipt hy v (t.play r.playback) ι ha).toDraw
      (k.moorage.air hx hy f ok t (visible_xy ..))
      (k.lift_sails z.rig.gala.movie hx hy f ok t ι ha plug)
  · intro I H U Z I' U' π u A m t ci bij pieces ι a ha
    choose A' sync row using pieces
    obtain ⟨_, _, _, _, l, _, fit⟩ := z.rig.light.split _ z.hd₀ z.off₀ bij u
    exact z.sample ⟨z.rig, z.pay.toReady, .vert, t, ha⟩ z.pay l fit sync row

lemma premiere : z.ledger.pact.Premiere b D c := by
  refine ⟨z.floats, z.raised.rings, z.raised.moorage, ?_⟩
  intro I J U V r x v A m crew loc d hd off pay L landed pol ι a pos
    _ _ _ e' n _ wind s low plug
  exact z.crosses ⟨z.rig, z.pay.toReady, crew, loc, pos⟩ pay landed wind low plug

end Dispatch
end

public theorem festival [RankQuotients.{0}]
    (gala : Gig.Gala W.toPalace D)
    (gov : GovernsG D W.toPallas)
    (up : ∀ {S}, g.S₀ ⊆ S → ∀ s, GUp (W.G S s) (W.bg.fuel g.setup) s)
    (inlet : W.Inlet)
    (strong : ∀ d : Donor W.T.K, d.p ∉ g.S₀ → g.setup.Strong d.p)
    (tempo : Rush.tempo.Valid)
    (vac : Vacuum.VacuumKit)
    (ticket : TicketKit)
    (fund : ∀ d hd, (W.Q d hd).Funded (W.bg.fuel g.setup)) :
    Festival W D := by
  rintro S h hs c light b _ e ⟨d, hd, off, pay⟩
  have := c.can
  obtain ⟨ν⟩ : Nonempty Multiplier := ⟨⟨1, zero_lt_one⟩⟩
  let z : Dispatch D c b e := ⟨⟨gala, gov, light, up light.covers _, inlet,
    strong, tempo, vac, ticket⟩, d, hd, off, pay, ν, fund d hd, inferInstance⟩
  exact ⟨_, rfl, z.premiere⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
