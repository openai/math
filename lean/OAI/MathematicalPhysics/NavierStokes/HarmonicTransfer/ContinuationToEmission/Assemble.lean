module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuationToEmission.Weaving.SeamRepairs
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SheetCirculationService
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Stitch
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Recover
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity

/-!
# Continuing through emission

Following §A16, we assemble a full trial of the cylinder with stress.
Given the seam correction of `Hem` (matching initial thread also), we
compute the outgoing thread, then use Gordian's source update.

Crucial point: the finished trial (which includes all fields) matches
on the seam *before* feedback. In particular we use the playing
recovery lemma to match moment packets. This makes the source update
respect silence without cutting its outputs.

Analyticity is automatic from composing disc-preserving maps.
We solve the resulting feedback on the source; the bridge follows
by stitching the emission solution to the earlier focusing one.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.ContinuationToEmission

open Analysis.AsymptoticField ThroughLayer VacuumFeedback
open scoped FastPack

namespace Weaving

/-! ## Seam lemmas

Early times in emission are in Pre; moreover they are out of the
Pre join, thus in Pre's exact-solution region. So we can transmit
Pre equations to the early part of emission when the fields involved
have been matched. -/

section

variable [Scale]

abbrev τ := Segment.pre.tile

theorem apart : timeTile.dom ⊆ FocusingFixedPoint.joinᶜ := by
  intro t ht hadj
  have h := (Adjacent.keep hadj).norm_eq (Segment.last_sub_full ht)
  exact norm_emissionTimescale_lt_Dawn.not_ge (h ▸ Time.norm_le ht)

theorem mem_s {x} (hx : x ∈ (timeTile.prod zTile).dom) (he : Early (Frame.t x)) :
    x ∈ (τ.prod zTile).dom :=
  ⟨Segment.mem_pre (Segment.last_sub_full hx.1) he, hx.2⟩

theorem mem_s' {x} (hx : x ∈ physS.dom) (he : Early (Frame.t x)) :
    x ∈ τ.physS.dom :=
  Tile.physS_mem.mpr (mem_s (physS_mem.mp hx) he)

theorem mem_q {x} (hx : x ∈ physQ.dom) (he : Early (Frame.t x)) :
    x ∈ τ.physS.qSlab.dom :=
  ⟨⟨mem_s' hx.1.1 he, hx.1.2⟩, hx.2⟩

theorem transmit {p p' : ExteriorPotential.Sheet τ} {q q' : Skt}
    (h : Packet.Sync seamTimes p q)
    (h' : Packet.Sync seamTimes p' q')
    (hp : Packet.Sync FocusingFixedPoint.joinᶜ p p') :
    Packet.Sync seamTimes q q' := by
  intro i x hx _ he
  have hx' := mem_s hx he
  exact (h i _ hx' hx he).symm.trans ((hp i _ hx' hx' (apart hx.1)).trans (h' i _ hx' hx he))

theorem transmit_zero {p : StripFld τ} {q : PhysQ}
    (h : TrigonometricField.Sync seamTimes p q)
    (hp : TrigonometricField.Sync FocusingFixedPoint.joinᶜ p (0 : StripFld τ)) :
    TrigonometricField.Sync seamTimes q (0 : PhysQ) := by
  intro x hx _ he
  have hx' := mem_q hx he
  exact (h _ hx' hx he).symm.trans (hp _ hx' hx' (apart (physS_mem.mp hx.1.1).1))

theorem hush {p : StripFld τ} {q : PhysQ} (h : TrigonometricField.Sync seamTimes p q)
    (hp : TrigonometricField.Sync FocusingFixedPoint.joinᶜ p (0 : StripFld τ)) :
      TrigonometricField.Silent q :=
  fun _ hx => transmit_zero h hp _ hx hx

/-- To recover moments, localize entirely in the emitting slab by
using the cutoff version of the Pre-side moment. -/
theorem recover_moment {p : ExteriorPotential.Sheet τ}
    {q : Skt} (hp : OnSeam p) (hq : Packet.Macro .wide q)
    {u : τ.physS.FVol} {v : timeTile.physS.FVol}
    (pu : τ.deckS.play p = totalF u)
    (qv : timeTile.deckS.play q = totalF v)
    (h : ∀ b i, TrigonometricField.Sync seamTimes (u b i) (v b i)) :
    Packet.Sync seamTimes p q := by
  obtain ⟨r, hr, slow⟩ := hp
  have m : TrigonometricField.Sync seamTimes (τ.deckS.play p) (deckS.play q) := by
    rw [pu, qv]
    exact TrigonometricField.Sync.totalF h
  have e : Packet.Silent (r - q) := by
    apply (Packet.silent_playS_iff (slow.sub hq.t)).mp
    rw [map_sub]
    intro x hx he
    have hx' := mem_s' hx he
    exact sub_eq_zero.mpr ((hr.playS _ hx' hx he).symm.trans (m _ hx' hx he))
  exact hr.right fun i _ hx _ he => sub_eq_zero.mp (e i _ hx he)

section

variable [Vacuum] {p : State τ} {a : Base τ} {e : State timeTile} {d : Base timeTile}
    (hp : p.Conforms a)
    (hpe : p.Exact a FocusingFixedPoint.joinᶜ)
include hp hpe

attribute [local irreducible] State.res State.stressRes

-- Match after threading. We have the layer as well as all wall variables
-- except moments; use moment recovery to conclude.
theorem match_all
    (he : Safe d e)
    (m : SeamMoments p)
    (hX : Packet.Sync seamTimes p.wall.X e.wall.X)
    (hip : Packet.Sync seamTimes p.wall.iPress e.wall.iPress)
    (hl : ∀ b i, MotionSync seamTimes (p.motion b i) (e.motion b i))
    (ht : ∀ b i, ThreadSync seamTimes (p.thread b i) (e.thread b i))
    (hy : ∀ b i, AreaSync seamTimes (p.Y b i) (e.Y b i))
    (hw : ∀ b i, TrigonometricField.Sync seamTimes (p.weight b i) (e.weight b i)) :
    State.Sync seamTimes p e := by
  constructor
  · intro v
    cases v with
    | X => exact hX
    | inner => exact hip
    | N =>
      exact recover_moment m.N he.N hp.moments.N he.moments.N fun b i => (hl b i).m
    | J =>
      exact recover_moment m.J he.J hp.moments.J he.moments.J fun b i => (hl b i).j
    | G =>
      exact recover_moment m.G he.G.macro hp.moments.G he.moments.G fun b i =>
        (hl b i).increment isOpen_early (ht b i) (hy b i) (hw b i)
    | defect =>
      intro i y hu hv hy
      exact (hpe.R i y hu hu (apart hv.1)).trans (he.silent_R i _ hv hy).symm
  · intro j b i
    cases j
    · exact (hl b i).u
    · exact (hl b i).v
    · exact (hl b i).w
    · exact (hl b i).m
    · exact (hy b i).sync
    · exact (ht b i).wx
    · exact (ht b i).wa
    · exact (ht b i).wq
    · exact (ht b i).k
    · exact hw b i

-- Once everything matches, the equations hold exactly through the seam.
theorem matched [ExteriorPotential.SliceAPI] (he : e.Valid d)
    (ha : Base.Sync seamTimes a d) (h : State.Sync seamTimes p e) :
    e.Exact d seamTimes ∧ Packet.Silent (e.wall.gap d) := by
  have hr := h.res hp.valid he isOpen_early
  have hs := h.stressRes hp.valid he isOpen_early
  have pr := h.wall.pressure ha hp.valid.wall he.wall isOpen_early .inner
  constructor
  · exact ⟨transmit (h.wall .defect) .zero hpe.R,
      transmit (h.wall .inner) pr hpe.inner,
      fun b i => transmit_zero (hr b i).first (hpe.axial b i),
      fun b i => transmit_zero (hr b i).second (hpe.angular b i),
      fun b i => transmit_zero (hr b i).third (hpe.mass b i),
      fun b i => transmit_zero (hs b i).wx (hpe.wx b i),
      fun b i => transmit_zero (hs b i).wa (hpe.wa b i),
      fun b i => transmit_zero (hs b i).wq (hpe.wq b i),
      fun b i => transmit_zero (hs b i).k (hpe.unit b i)⟩
  · have hg : Packet.Sync FocusingFixedPoint.joinᶜ (p.wall.gap a)
      (0 : ExteriorPotential.Sheet τ) := by
      rw [hp.gap]
      simpa only [map_zero] using hpe.R.red
    have hz := transmit (h.wall.gap ha hp.valid.wall he.wall isOpen_early)
      (.zero (b := timeTile.prod zTile)) hg
    exact fun i _ hx => hz i _ hx hx

end

theorem minor [Params] [Capacity] {c : Call} (h : c.OK) : Minor c.target := by
  have h₀ := h.request.target
  have h₁ := h.common
  refine ⟨?_, fun l => TrigonometricField.Rate.sub (h₀.2 l) (h₁.tellSlow l)⟩
  exact um_sub (h₀.1.trans (by tfast)) (h₁.tellSmall.trans (by tfast))

/-- From virtual to actual jet readout: the required packet targets
change by the same amount as the readout, thanks to jet feedback. -/
theorem readback [Capacity] [Meters] [Shade] {g j g' : Cap.Goal} {f f' : Skt}
    (h : Rectification.Reads f (g + j))
    (he : (fun l => readProbe l f') = (fun l => readProbe l f) - j + g') :
    Rectification.Reads f' (g + g') := by
  intro l t ht ht'
  have h := h l t ht ht'
  have he : readProbe l f' = readProbe l f - j l + g' l := congrFun he l
  simp only [he, Pi.add_apply, TrigonometricField.add_apply,
    TrigonometricField.sub_apply, map_add, map_sub] at h ⊢
  rw [add_right_comm, sub_add_eq_add_sub, h, ← add_assoc, add_sub_cancel_right, add_assoc]

end

/-! ## Trial definitions -/

wvariable VacuumFeedback.API Prelude FocusingFixedPoint.Solver
  FocusingFixedPoint.Nominal Birth LayoutBounds Shade ElasticDrive.Demand

abbrev height (z : Shuttle) := VacuumFeedback.Y z.2 (top z) (hem z)

/-- String solver input: repair from Hem, area given by mass
moments, seed matching Pre on the seam. -/
def req (z : Shuttle) (b : Block) (i : Strip) : SheetCirculation.Request :=
  ((z.2.sent b i, action z b i), height z b i, seed z.note b i)

section
wvariable SheetCirculation.Service

/-- Thread solution with prescribed weight. -/
def warp (z : Shuttle) : VacuumFeedback.Warp :=
  (fun b i => SheetCirculation.Service.solve b i (req z b i), Prelude.weight z.note)

/-- Emission candidate. No fixed point needed yet. -/
def provisional (z : Shuttle) := finish z.2 (top z) (hem z) (warp z)

/-- Feedback on the source. Both worlds are updated, the wet one
using the assembled cylinder. -/
def step (z : Shuttle) := update z.2 (top z) (hem z) (warp z) z.1.target

end

/-! ## Trial solution, strictness, seam agreement -/

namespace Trial

variable {z : Shuttle} (h : Trial z)
include h

omit [VacuumFeedback.API] in
theorem inputs : Inputs z.2 (top z) (hem z) := ⟨h.source, h.supplies.shallow, h.good⟩

theorem ready : Ready z.2 (top z) (hem z) := API.ready h.inputs

theorem area_sync (b i) : AreaSync seamTimes ((early z).Y b i) (height z b i) := by
  have v := h.along.conforms
  refine ⟨?_, v.valid.unit b i, unit_of_bound (h.ready.area b i).norm⟩
  rw [v.Y]
  exact sync_area ((h.supplies.base .y).add h.X.red)
    (fun b i => (h.motion b i).m) b i

/-- Despite only having a partial state, we can already match this
residual on the overlap because the needed inputs match. -/
theorem seam (b i) :
    SheetCirculation.Silent (threadRes (action z b i) (seed z.note b i) (height z b i)) := by
  have k : ThreadSync seamTimes ((early z).stressRes b i)
      (threadRes (action z b i) (seed z.note b i) (height z b i)) :=
    (h.motion b i).threadRes isOpen_early (h.thread b i) (h.area_sync b i)
  have p := h.pre_exact
  exact ⟨hush k.wx (p.wx b i), hush k.wa (p.wa b i), hush k.wq (p.wq b i),
    hush k.k (p.unit b i)⟩

wvariable Release.Law

theorem request (b i) : SheetCirculation.Good b i (req z b i) := by
  have k := h.ready
  have q := h.quality b i
  have close (f) {d} (hd : TrackFit .wide (track b i) d Repair.radius) :
      TrackFit .wide (track b i) (f + d - f) SheetCirculation.near := by
    rw [add_sub_cancel_left]
    exact hd.mono (by tfast)
  refine ⟨k.area b i, h.source.sent b i,
    ?_, ?_, ?_, q.wx, q.wa, q.wq, h.seam b i, ?_⟩
  · exact close (z.2.l .wet b i).u (h.good.u b i)
  · exact close (z.2.l .wet b i).v (h.good.v b i)
  · exact VacuumFeedback.motion_w _ h.good b i
  · intro x hx he
    change 0 < cre ((seed z.note b i).k x)
    rw [← (h.thread b i).k _ (mem_q hx he) hx he]
    exact h.along.layer.positive b i x (mem_q hx he)

wvariable SheetCirculation.Law

theorem solution (b i) : SheetCirculation.Solution b i (req z b i) ((warp z).thread b i) :=
  SheetCirculation.Law.good (h.request b i)

theorem thread_sync (b i) :
    ThreadSync seamTimes ((early z).thread b i) ((provisional z).thread b i) := by
  have k := h.thread b i
  have s := (h.solution b i).seam
  exact ⟨hush_sub k.wx s.wx, hush_sub k.wa s.wa, hush_sub k.wq s.wq, hush_sub k.k s.k⟩

theorem woven : (warp z).Good :=
  ⟨fun b i => (h.solution b i).toThreadOK,
    fun b i => (h.supplies.weight b i).mono (by tfast)⟩

theorem safe : Safe (top z) (provisional z) := h.ready.safe h.woven

/-- All fields match across the seam, for every trial source! -/
theorem sync : State.Sync seamTimes (early z) (provisional z) :=
  match_all h.along.conforms h.pre_exact h.safe h.moments
    h.X h.pressure h.motion h.thread_sync h.area_sync h.supplies.weight_sync

theorem strict [ExteriorPotential.SliceAPI] : (emissionTimescale • step z).Good := by
  have m := matched h.along.conforms h.pre_exact h.safe.valid h.supplies.base h.sync
  exact h.ready.strict h.woven m.1 m.2 (minor h.note.call)

/-- At a fixed point we solve the desired system with readout. -/
theorem lands (fp : z.2 = step z) :
    Last (provisional z) (top z) ∧
    Rectification.Reads ((provisional z).wall.flat (top z) .inner)
      (ElasticDrive.Demand.target + z.1.target) := by
  have stress (b i) : (provisional z).stressRes b i = 0 := (h.solution b i).solves
  have result := h.ready.solves h.woven fp stress
  exact ⟨result.1, readback h.reads result.2⟩

end Trial

/-! ## Analytic feedback and final assembly -/

wvariable Release.Law SheetCirculation.Law
  FocusingFixedPoint.IsFocusingSolution FocusingFixedPoint.NominalLaw PreludeOK

theorem discs {f : 𝓡 → Shuttle} (df : Disc f) (hf : ∀ z, ‖z‖ < 1 → Trial (f z)) :
    Disc (fun z => step (f z)) ∧ Disc (fun z => provisional (f z)) := by
  have sx : ∀ z, ‖z‖ < 1 → (f z).2.Good := fun z hz => (hf z hz).source
  have dn : Disc (fun z => (f z).note) := df.fst.prodMk (rig_reed df.snd sx)
  have hn := fun z hz => (hf z hz).note
  have dg := API.disc df.snd (PreludeOK.ebase dn hn) (rig_repair dn hn)
    (fun z hz => (hf z hz).inputs)
  have dr (b i) : Disc (fun z => req (f z) b i) :=
    ((Source.rig_sent b i df.snd sx).prodMk (dg.motion b i)).prodMk
      ((dg.Y.apply₂ b i).prodMk (rig_seed b i dn hn))
  have dw : Disc (fun z => warp (f z)) :=
    (Disc.pi₂ fun b i =>
      SheetCirculation.Law.rig b i (dr b i) (fun z hz => (hf z hz).request b i)).prodMk
        (PreludeOK.weight dn hn)
  have dt : Disc (fun z => (f z).1.target) :=
    df.fst.fst.snd.fst.sub df.fst.snd.snd.snd
  have hw := fun z hz => (hf z hz).woven
  exact ⟨dg.update dw hw dt, dg.finish dw hw⟩

end Weaving

open Weaving

public theorem bridgeStep :
    WStep (ElasticDrive.Flight ElasticDrive.FullBounds ElasticDrive.ReadFlight WideOnly SceneLaw
      Release.Law Spool.Law FocusingFixedPoint.IsFocusingSolution
        FocusingFixedPoint.NominalLaw FocusingFixedPoint.NominalSync PreludeOK
      ExteriorPotential.SliceAPI SheetCirculation.Law VacuumFeedback.API)
      (ThroughLayer.Tune TuneOK EmissionFeedback BridgeOK : FromWork) := by
  filter_upwards
  intros

  -- Feedback has analytic dependence, and strict source bound
  -- since the seam equations are exact on *all* trials.
  have hb : IsBox sourceSet := Source.box
  have hr : RigOn step shuttleSet :=
    fun _ d hd => (discs d (fun z hz => trial (hd z hz))).1
  have e : ‖emissionTimescale⁻¹‖ < 1 := by tfast
  obtain ⟨x, dx, maps, hx⟩ := hb.solve (fun c y => step (c, y)) hr e
    (fun c hc y hy => ⟨_, (trial (z := (c, y)) ⟨hc, hy⟩).strict,
      inv_smul_smul₀ (cpowN_pos _).ne' _⟩)

  -- The selected grating.
  let u (c : Call) : Shuttle := (c, x c)
  have t {c} (hc : c ∈ callSet) : Trial (u c) :=
    trial ⟨hc, maps hc⟩
  let tune : ThroughLayer.Tune := ⟨reed ∘ x⟩
  have ht : TuneOK :=
    ⟨fun _ hc => (t hc).note, fun _ hc => (t hc).near,
      RigOn.id.prodMk (rig_reed.comp dx maps)⟩

  -- Stitch the cylinders and their data.
  let bridge : EmissionFeedback := {
    emission := fun c => provisional (u c)
    full := fun c => Stitching.state (early (u c)) (provisional (u c))
    fullBase := fun c => Stitching.base (bottom (u c)) (top (u c)) }
  have ss {c} (hc : c ∈ callSet) := Stitching.aligned (t hc).sync
  have sb {c} (hc : c ∈ callSet) := Stitching.based (t hc).supplies.base
  have solves : ∀ c ∈ callSet, Solves c := by
    intro c hc
    have h := t hc
    obtain ⟨last, reads⟩ := h.lands (hx c hc).symm
    refine ⟨(ss hc).1, (sb hc).1, (ss hc).2, (sb hc).2, h.before, rfl, ?_, last, reads⟩
    rintro (_ | _)
    · exact h.along
    · exact Stitching.result (ss hc) (sb hc) h.along last

  have ds := rig_state.comp ht.rig ht.maps
  have db : RigOn Prelude.base noteSet := PreludeOK.wind.snd.fst.fst
  have dp := db.comp ht.rig ht.maps
  have de := PreludeOK.ebase.comp ht.rig ht.maps
  have dm : RigOn EmissionFeedback.emission callSet :=
    fun _ d hd => (discs (d.prodMk (dx d hd)) (fun z hz => t (hd z hz))).2
  have ok : BridgeOK := by
    refine ⟨solves, ?_, ?_, dm, de⟩
    · rintro (_ | _)
      · exact ds
      · exact fun _ d hd => Stitching.disc (ds d hd) (dm d hd) (fun z hz => ss (hd z hz))
    · rintro (_ | _)
      · exact dp
      · exact fun _ d hd => Stitching.disc_base (dp d hd) (de d hd) (fun z hz => sb (hd z hz))

  have hw : FromWork := by
    constructor
    intro c hc
    have h := t hc
    exact ⟨x c, h.source, h.ready.close h.woven⟩

  exact ⟨tune, ht, bridge, ok, hw⟩

end HarmonicTransfer.ContinuationToEmission

end

end OAI.MathematicalPhysics.NavierStokes
