module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationTransmission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationLane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationParams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationPack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DeskMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.AlmanacLoader
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DressingPrime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DressingSewing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR.Field

/-!
# Preparing the station solver for computation

Cf. Vp. The ticket press works from a calibrated base station with
desk, and can approximate a recipe to any precision. With a good
approximation, for small requests the solver succeeds on the nose
(`Press.Packed`); our job is to keep ordinary station properties
not included in the solver's specification and transfer them to
the actual hardware and factory.

* `Sending.send`: using continuation (`BackAPI`), near such a base
  the station virtues come back to the extent we need even with
  detuning. Transmission of everything needed follows from settings
  and closeness.
* `Press.Packed.gleaming`: hence transmission in the first limit,
  simultaneously improving the recipe approximation and shrinking
  the request. In particular for perfect base request (unperturbed
  controls) the solver outputs work as secondary bases. At such
  a working station we get transmission in the second limit,
  approximation fixed.
* As the actual ticket factory is made on such a press, this yields
  `GleamingMaster`. Hence `TransmissionChannel` (via the `ChannelMaster`
  properties; see `gleaming_channel`).
* Surface and lane channel facts for downstream use.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
set_option genSizeOf false

noncomputable section

section
open scoped FilterAll Ultra.UPar

open Cal Ultra Filter Set
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Normed
open Venue (site)

variable {θ : Turf}

private lemma pitch_room (h : θ.Valid) : θ.S * 9 / 10 + 1 ≤ θ.pitch := by
  unfold Turf.pitch Turf.sound Turf.cash
  upar at h.tower

section

/-! ## Closeness -/

private lemma near_dial {ι : Type} {x : Hy (ι → ℝ)} {a : ι → ℝ}
    (h : x - a ≺₀g[dialGauge] 1) : Near (𝓝 a) x := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply near_nhds_iff.mpr
  simp only [dist_eq_norm_sub]
  apply little_one_iff.mp
  apply Budget.little_base.mp
  apply gbound_ofNorm_iff.mp
  exact h.map (.of_forall (fun _ he => he.2 i))

private lemma tends_of_near {E F α : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : Filter α} [L.IsCountablyGenerated] {c : α} (hc : pure c ≤ L)
    {f : α → E → F} {g : E → F} {n : WithTop ℕ∞} {s : Set E}
    (h : ∀ x : Hy α, Near L x → TendsCOn n uf (fun _ => f x) g s) :
    TendsCOn n L f g s :=
  have hn : Near L c := tendsto_const_pure.mono_right hc
  fun y hy => TendsCAt.of_near (h c hn y hy).contDiffAt fun x hx => h x hx y hy

private lemma little_self {α : Type} [AddCommGroup α] [Module ℝ α]
    {p : Gauge α} {x : α} (h : p.Valid) : x - x ≺₀g[p] 1 := by
  simpa only [sub_self] using h.evValid.zero

variable [Cusp.Engine]

open scoped Weyl.Fast

private lemma close_self (s : Console θ) : s.Close s where
  near := {
    period := .of_forall rfl
    damp := .of_forall rfl
    cut := .of_forall rfl
    setup := .refl
    freq := by simp only [sub_self]; exact .zero
    rates := by simp only [sub_self, norm_zero]; exact .zero
    tape := ⟨1, one_pos, little_self (Page.ink_valid ..)⟩
    image := little_self (Take.brightness_valid θ)
  }
  cap := .of_forall rfl
  east := .refl
  job := .of_forall rfl
  kit := .of_forall rfl
  device := .of_forall rfl
  v := little_self Ground.Iso_valid
  xi := little_self slotGauge_valid
  knobs := little_self dialGauge_valid
  slip := little_self dialGauge_valid
  tilt := little_self dialGauge_valid

private lemma Console.Close.congr {s : Console θ} {t u : Hy (Console θ)}
    (h : s.Close t) (e : Ev (u = t)) : s.Close u := by
  obtain ⟨R, hR, ht⟩ := h.near.tape
  refine {
    near := {
      period := h.near.period.mp ?_
      damp := h.near.damp.mp ?_
      cut := h.near.cut.mp ?_
      setup := {
        keys := h.near.setup.keys.mp ?_
        wires := h.near.setup.wires.congr ?_
        upper := fun _ hε => (h.near.setup.upper _ hε).mp ?_
      }
      freq := fun _ hc => (h.near.freq hc).mp ?_
      rates := fun _ hc => (h.near.rates hc).mp ?_
      tape := ⟨R, hR, ht.congr ?_⟩
      image := h.near.image.congr ?_
    }
    cap := h.cap.mp ?_
    east := {
      keys := h.east.keys.mp ?_
      wires := h.east.wires.congr ?_
      upper := fun _ hε => (h.east.upper _ hε).mp ?_
    }
    job := h.job.mp ?_
    kit := h.kit.mp ?_
    device := h.device.mp ?_
    v := h.v.congr ?_
    xi := h.xi.congr ?_
    knobs := h.knobs.congr ?_
    slip := h.slip.congr ?_
    tilt := h.tilt.congr ?_
  } <;> exact e.mono fun he => by beta_reduce; rw [he]; try exact id

/-! ## Data to transmit relative to reference console -/

private structure Sent (s t : Console θ) (q : Req) : Prop where
  air : t.OnAir
  graft : t.site = s.graft t.toRun t.cmd
  sync : s.Synchronized t
  k : t.k = q.h ^ (-Param.bStar)
  slip : t.cmd.slip = q.slip
  tilt : t.cmd.tilt = q.tilt
  output : ∀ i ∈ t.board, t.outputs i = q.target i

private lemma Sent.rebase [GraftAPI] {s t v : Console θ} {a q : Req}
    (ht : Sent s t a) (hv : Sent s v q) : Sent t v q :=
  have f := ht.sync
  have g := hv.sync
  { hv with
    graft := hv.graft.trans (Console.graft_rebase ht.graft (f.job.trans g.job.symm)).symm
    sync := {
      period := g.period.trans f.period.symm
      scene := g.scene.trans f.scene.symm
      east := g.east.trans f.east.symm
      cut := g.cut.trans f.cut.symm
      damp := g.damp.trans f.damp.symm
      job := g.job.trans f.job.symm
      kit := g.kit.trans f.kit.symm
      device := g.device.trans f.device.symm
      presets := fun i hi => by
        rw [f.job] at hi
        exact (g.presets i hi).trans (f.presets i hi).symm
      move := g.move.trans (by rw [f.move, Shell.move_move])
    }
  }

omit [Cusp.Engine] in
private lemma k_base (a : ℝ) : (Req.base a).h ^ (-Param.bStar) = 0 :=
  Real.zero_rpow (neg_ne_zero.mpr (by unfold Param.bStar; positivity))

omit [Cusp.Engine] in
private lemma target_base (a : ℝ) (i : Meter) : (Req.base a).target i = 0 := by
  cases i <;> rfl

variable [SiteCore] [SiteData] [Tracks] {e : Env} {s : Console e.θ}

private structure Sending (e : Env) (s : Console e.θ) : Prop where
  fitted : Fitted e true s
  stable : s.Stable
  pads : s.Pads

private lemma Sending.self [GraftAPI] [KeyAPI] (hs : Sending e s)
    (ha : s.OnAir) (hc : s.Cold) (a : ℝ) : Sent s s (Req.base a) :=
  have hl := hs.fitted.latch
  have d := hl.deck
  have stereo := KeyAPI.stereo d.duet.story d.cues.marks hl.keyed (MR.periodic_met ha.on.period)
  have z := stereo.2
  { air := ha
    graft := (Console.graft_self hl.keyed).symm
    sync := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, (Shell.move_self _).symm⟩
    k := hc.1.trans (k_base a).symm
    slip := hc.2.1
    tilt := hc.2.2
    output := fun i hi => by
      rw [target_base]
      cases i with
      | alloc i => exact congrFun (congrFun d.cues.muted i.1) i.2
      | row r => exact z.row r ((row_mem_board ..).mp hi)
      | pin => exact z.pin (stereo.1.pin_mem.mp hi) }

variable [Gear.Climate] [BackAPI]

private lemma Sending.returned (hs : Sending e s)
    {t : Hy (Console e.θ)} {q : Hy Req}
    (h : Ev (Sent s t q)) (hc : s.Close t) :
    Return e true s t :=
  hs.fitted.back hc (h.mono Sent.air) (h.mono Sent.graft) (.inr hs.pads)

private lemma Sending.live [GraftAPI] (hs : Sending e s)
    {t : Hy (Console e.θ)} {q : Hy Req}
    (h : Ev (Sent s t q)) (hc : s.Close t) :
    Ev (Transmitted e t q) := by
  have r := hs.returned h hc
  filter_upwards [h, r.duet, r.stereo, r.golden, r.limit.priced.venue, r.stable hs.stable]
    with _ ht duet stereo golden ready stable
  exact {
    duet
    stereo
    air := ht.air
    golden
    ready
    stable
    slip := ht.slip
    tilt := ht.tilt
    k := ht.k
    output := ht.output
    muted := ht.air.union.mute (fun i hi => ht.output (.alloc i) ((alloc_mem_board ..).mpr hi))
    detune := fun i hi => (stereo.detune hi).trans (ht.air.zero i hi)
    row := fun r hr => (stereo.row hr).trans (ht.output _ ((row_mem_board ..).mpr hr))
    scale := fun hp => by
      rw [duet.story.period]
      exact (stereo.pin hp).trans (ht.output _ (stereo.pin_mem.mpr hp)) }

private lemma Sending.resend (hs : Sending e s)
    {t : Hy (Console e.θ)} {a : ℝ}
    (h : Ev (Sent s t (Req.base a))) (hc : s.Close t) :
    Ev (Sending e t) :=
  have cold : Ev t.Cold :=
    h.mono fun g => ⟨g.k.trans (k_base a), g.slip, g.tilt⟩
  have r := hs.returned h hc
  have fitted := r.fitted cold (h.mono fun g i => (g.output i i.2).trans (target_base a _))
  filter_all _ => ⟨¡fitted, ¡(r.stable hs.stable), ¡(r.pads hs.pads)⟩

/-! ## Sending -/

variable [Stage] [LatchAPI] [GraftAPI] [PaletteAPI] [PaletteGearAPI] [LoaderAPI] [FamiliarAPI]

private lemma Sending.send (hs : Sending e s)
    {L : Filter (Console e.θ × Req)} [cg : L.IsCountablyGenerated]
    {a : Req} (center : pure (s, a) ≤ L)
    (sent : ∀ᶠ x in L, Sent s x.1 x.2)
    (close : ∀ {x : Hy (Console e.θ × Req)}, Near L x → s.Close x.1) :
    Transmission e s a L :=
  have ret {x : Hy (Console e.θ × Req)} (hx : Near L x) : Return e true s x.1 :=
    hs.returned (hx.ev sent) (close hx)
  have latch := hs.fitted.latch
  have tuned := latch.tuned
  have live : s.Live 500000 := tuned.toLive.of_le le_top
  { bare := hs.fitted.bare
    keyed := latch.keyed
    tuned
    baffled := hs.pads.1
    shrouded := hs.pads.2
    cg
    center
    live := eventually_iff_near.mpr fun _ hx => hs.live (hx.ev sent) (close hx)
    fixed := sent.mono fun _ h => h.sync
    close := close
    limit := fun hx => (ret hx).limit
    check := by
      obtain ⟨p, C, hl⟩ := tuned.toMellow.exists_loaded live
      refine ⟨p, C, hl.base, eventually_iff_near.mpr ?_⟩
      intro x hx
      have sent := hx.ev sent
      exact hl.check
        ⟨(close hx).near.familiar live.valid, live,
          sent.mono fun h => h.air.on.toLive.of_le le_top⟩
        (sent.mono fun h => by
          have adm := h.air.admit
          rwa [Cmd.rack, h.sync.job, h.sync.kit] at adm)
        (.inr hs.pads.1)
    strong := {
      same := eventually_iff_near.mpr fun _ hx => (ret hx).strong.same
      coated := eventually_iff_near.mpr fun _ hx => (ret hx).strong.coated
      tends := tends_of_near center fun _ hx => (ret hx).strong.tends
      tends_f := tends_of_near center fun _ hx => (ret hx).strong.tends_f
    }
    g := tends_of_near center fun _ hx => (ret hx).tends
    program := tendsto_iff_near.mpr fun _ hx => (ret hx).program
    slots := tends_of_near center fun _ hx =>
      GBound.cube_tendsCOn_sub
        ((close hx).near.image.map (.of_forall fun _ h => h.2.1))
        (pitch_room live.valid) isOpen_univ tuned.pitch
    knobs := tendsto_iff_near.mpr fun _ hx => near_dial (close hx).knobs
    slip := tendsto_iff_near.mpr fun _ hx => near_dial (close hx).slip
    tilt := tendsto_iff_near.mpr fun _ hx => near_dial (close hx).tilt }

/-! ## The press -/

variable [DeskService] [DeskAPI] [KeyAPI]

private lemma Press.gleaming_of {p : Press e.θ}
    (hp : p.Packed) (hs : Sending e p.base) (plant : p.desk.plant = p.base.graft) :
    Press.Gleaming e p := by
  have air := DeskAPI.air hp.works
  -- read the data for a transmission from the packed solver flow
  have sent : ∀ᶠ x in p.roll, Sent p.base (p.ticket x.1 x.2) x.2 := by
    apply eventually_iff_near.mpr
    intro y hy
    have f := hp.flow hy
    filter_upwards [f.air, f.cast, f.site, f.read] with _ h c graft read
    rw [plant] at graft
    exact {
      graft
      air := h
      sync := {
        period := c.period
        scene := c.scene.trans air.on.shrink.symm
        east := c.east
        cut := c.cut
        damp := c.damp
        job := c.job
        kit := c.kit
        device := c.device
        presets := fun i hi => (congrFun c.knobs i).trans
          (((hp.routed y.1).preset _ hi).trans (hp.presets y.1 i hi))
        move := by rw [ticket, graft]; rfl }
      k := c.k
      tilt := c.tilt
      slip := c.slip
      output := fun i hi => congrFun read ⟨i, c.board ▸ hi⟩ }
  constructor
  · apply hs.send p.base_current
    · exact eventually_sup.mpr ⟨hs.self air (DeskAPI.cold hp.works) _, sent⟩
    · intro x hx
      rcases p.near_current hx with e | ⟨y, hy, e⟩
      · exact (close_self _).congr (e.mono (congrArg Prod.fst))
      · exact (hp.flow hy).close.congr (e.mono (congrArg Prod.fst))
  · -- rebase at each late working center
    have new : ∀ᶠ n in atTop, Sending e (p.ticket n p.center) := by
      apply eventually_iff_near.mpr
      intro n hn
      have hy : Near p.roll (n, p.center) :=
        hn.tendsto.prodMk (tendsto_const_pure.mono_right p.pure_le_pulse)
      exact hs.resend (hy.ev sent) (hp.flow hy).close
    filter_upwards [new, sent.curry, hp.late] with n hs sent late
    apply hs.send (p.base_future n)
    · have center : Sent p.base (p.ticket n p.center) p.center := sent.filter_mono p.pure_le_pulse
      exact eventually_map.mpr (sent.mono fun _ h => center.rebase h)
    · intro x hx
      obtain ⟨q, hq, e⟩ := p.near_future hx
      exact (late q hq).1.congr (e.mono (congrArg Prod.fst))

variable [Costumer] [CostumerAPI] [SewingAPI] [PrimedAPI] [StoryAPI]

theorem Press.Packed.gleaming {p : Press e.θ} (hp : p.Packed)
    (hs : Staffed e p.desk) : Press.Gleaming e p :=
  have h := (CostumerAPI.gift hs).primed
  Press.gleaming_of hp
    ⟨h.rendered.bare.fitted h.keyed, h.stable, h.baffled, h.shrouded⟩
    (SewingAPI.graft hs)

theorem via_press [Studio] [CoreSeed] [Spotlight] [MasterCasting] [Pressing] :
    GleamingMaster where
  gleaming := filter_all _ => Press.Packed.gleaming ¡Pressing.packed ¡MasterCasting.staffed

end

/-! ## Less is more -/

private lemma iso_room (h : θ.Valid) : θ.S - 200 + 1 ≤ θ.S - 100 := by
  upar at h.tower

private lemma iso_cd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {j k : ℕ} {f : Ground F} (h : (Ground.Iso k univ).mem f) (hj : j + 1 ≤ k) :
    ContDiff ℝ j f.uncurry :=
  contDiffOn_univ.mp <| Ground.cube_contDiffOn (Gauge.cube_of_le h.choose_spec hj) isOpen_univ

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] {e : Env}

variable [Bench] [Scope] [Venue] [Display] {s : Station}

lemma Transmitted.surface {q : Req} (h : Transmitted e (view s e.θ) q) :
    Surface e s :=
  have hs := h.duet.story
  have hu := h.air.union
  have ho := h.air.on
  { posture := hs.posture
    period := hs.period.symm
    rates := hs.rates.symm
    cap := hs.cap
    west := ho.shrink
    cipher := hu.cipher
    i := hs.mantle.i
    e := fun z hz => hs.mantle.e z (hs.cap ▸ hz)
    per_u := ho.periodic.u
    per_v := hu.period
    cd_u := iso_cd h.air.high (iso_room ho.valid)
    cd_v := iso_cd hu.iso (pitch_room ho.valid) }

lemma Transmitted.locker {q : Req} (h : Transmitted e (view s e.θ) q)
    {P : ℝ} (per : Scope.P s = P) :
    Locker e P s q :=
  have hs := h.stereo
  have vt : e.θ.Valid := h.air.on.valid
  { surface := h.surface
    story := h.duet.story
    period := per
    job := per ▸ hs.job
    works := hs.works.of_le (by upar at vt.tower)
    accepts := hs.actual
    source := hs.source_actual
    detune := fun i hi => eq_neg_of_add_eq_zero_left (h.detune i hi)
    slip := h.slip
    tilt := h.tilt
    rows := h.tilt ▸ h.row }

variable [Stage] [Gear.Climate]

lemma TransmissionAt.surface [StoryAPI] {L : Stream} {a : Req}
    (h : TransmissionAt e s a L) (cg : L.IsCountablyGenerated) :
    SurfaceAt e s L :=
  have air := h.base.air
  have hs := h.base.surface
  have vt : e.θ.Valid := air.on.valid
  have close {x : Hy (Station × Req)} (hx : Near L x) :
      (view s e.θ).Close (view x.1 e.θ) :=
    h.close (hx.map tendsto_map)
  have fx := eventually_map.mp h.fixed
  { center := hs
    good := h.bare.good
    eventually := (eventually_map.mp h.live).mono fun _ hx => hx.surface
    move := fx.mono fun _ hx => hx.move
    scene := fx.mono fun _ hx => hx.scene
    east := fx.mono fun _ hx => hx.east
    damp := fx.mono fun _ hx => hx.damp
    rates := tendsto_iff_near.mpr fun _ hx => near_nhds_iff.mpr (by
      simpa only [dist_eq_norm_sub] using little_one_iff.mp (close hx).near.rates)
    u := fun z hz => TendsCAt.of_near hs.cd_u.contDiffAt fun _ hx => by
      exact GBound.iso_tendsCOn_sub ((close hx).near.image.map (.of_forall fun _ h => h.1))
        (iso_room vt) air.high z hz
    v := fun z hz => TendsCAt.of_near hs.cd_v.contDiffAt fun _ hx =>
      (close hx).v.iso_tendsCOn_sub (pitch_room vt) air.union.iso z hz
    g := fun z hz =>
      have le : e.farm.j ≤ e.θ.display := by
        change 101 * e.θ.M ≤ e.θ.S / 100000 / 100
        upar at vt.tower
      ((h.g z hz).of_le (by exact_mod_cast le)).reindex tendsto_map }

theorem via_surfaces [CoreSeed] [Device] [Program] [Stock] [Channel] [ChannelOK]
    [TransmissionChannel] [StoryAPI] : SurfaceChannel where
  now := filter_all _ => (¡TransmissionChannel.now).surface ¡ChannelOK.current_cg
  later := filter_all _ => (¡TransmissionChannel.later).surface ¡ChannelOK.future_cg

open Display (cmd)

lemma TransmissionAt.procession {a : Req} {L : Stream} (h : TransmissionAt e s a L)
    (surf : SurfaceAt e s L) {P : ℝ} (per : Scope.P s = P) :
    Procession e P s a L Prod.fst Prod.snd := by
  have base := h.base.locker per
  have legit := base.story.legit
  have vt : e.θ.Valid := legit.farm.turf
  have live := eventually_map.mp h.live
  have perI {t : Station} (hs : Surface e t) (ht : Scope.P t = P) :
      Function.Periodic (site t).i (tx (cmd s).job.P 0) := by
    rw [base.job]
    change Function.Periodic _ (tx P 0)
    rw [← hs.period.trans ht]
    exact hs.header.echo.back .i
  have rad_near {y : V 4} (hy : y ∈ socketRegion) :
      ∀ᶠ z in 𝓝 y, rad (sp z) ≤ 0.14 :=
    (continuous_rad.comp continuous_sp).continuousAt.eventually <|
      ge_mem_nhds (lt_trans hy (show (0.133 : ℝ) < 0.14 by norm_num))
  have ti := Cyl.tendsCOn_back (WithTop.coe_le_coe.mpr le_top) h.g .i
  have le : 8 * e.θ.J + (cmd s).job.loss ≤ e.θ.display := by
    rw [base.job, legit.job_loss]
    unfold Turf.display Turf.xt
    upar at vt.tower
  have two : 2 ≤ e.θ.display := by
    change 2 ≤ e.θ.S / 100000 / 100
    upar at vt.tower
  have p := surf.period.mono (fun _ hp => hp.trans per)
  exact {
    base
    keyed := h.keyed
    eventually := live.mp (p.mono fun _ hp hx => hx.locker hp)
    same := (eventually_map.mp h.fixed).mono fun _ hx => ⟨hx.job, hx.kit, hx.presets⟩
    strong := h.strong.reindex tendsto_map
    rates := surf.rates
    slots := fun _ hz => (h.slots _ hz).reindex tendsto_map
    metric := {
      tends := fun y _ => by
        have r := (ti y trivial).reindex (tendsto_map (f := viewReq e.θ) (x := L))
        exact r.of_le (Nat.cast_le.mpr le)
      base := fun y hy => {
        cd := (ti y trivial).contDiffAt.of_le (Nat.cast_le.mpr two)
        sliced_near := (rad_near hy).mono fun _ hz => surf.center.header.base.sliced_i hz
      }
      sliced := fun _ hy =>
        (tendsto_fst.eventually surf.eventually).mp
          ((tendsto_snd.eventually (rad_near hy)).mono fun _ hz hs => hs.header.base.sliced_i hz)
      periodic := perI surf.center per
      eventuallyPeriodic := surf.eventually.mp (p.mono fun _ hp hs => perI hs hp)
    }
    knobs := fun i _ => tendsto_pi_nhds.mp (h.knobs.comp tendsto_map) i
    slip := by
      have sl := h.slip
      rw [h.keyed.slip] at sl
      exact fun i _ => ⟨tendsto_pi_nhds.mp (sl.comp tendsto_map) i,
        live.mono fun _ hx => hx.air.nonneg i⟩
  }

theorem via_kitLane [CoreSeed] [Device] [DeviceOK] [Program] [Stock] [Channel]
    [TransmissionChannel] [SurfaceChannel] [StockParams] : KitLane where
  now := filter_all _ => (¡TransmissionChannel.now).procession ¡SurfaceChannel.now
    ((¡StockParams.standard.period).trans (¡Param.cal_P).symm)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Stab.via_press SmoothBranching.Stab.via_surfaces SmoothBranching.Stab.via_kitLane

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
