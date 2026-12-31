module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DressingChanging
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DressingShowcase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DressingSewing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DressingWires
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationPack
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Dressed for the workshops

We use the equipped desks and the tuning chart to supply:

* calibration-preserving nudges, including off-box marker freedom
  (Hj1);
* workshop charts for the genericity construction;
* persistent stable readiness for the final firmware (Hc8, Vp).

Here `BackAPI` is used for the move from a working calibration;
it handles closure of rank and site properties and thus recurrence
of the invariant through steps before and after stabilization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Dressing

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped Ultra.UPar

open Cal _root_.Set _root_.Filter Ultra
open scoped Topology FastInstances

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] {e : Env}

/-! ## The invariant after stabilization -/

section
variable [Hb.Skill]

public structure Primed (e : Env) (s : Console e.θ) : Prop where
  fit : Fitted e true s
  built : Page.Built e.θ s.tape
  st : s.Stable
  hall : ∃ G, Grand e true s.site G
  pads : s.Pads
  kit : s.cmd.kit.Ready s.cmd.job
  dir : ∀ i, ∃ q : ℚ, s.cmd.device.dir i = q
  simple : s.damp.Simple s.P

variable [DeskService]

public structure Staffed (e : Env) (d : Desk e.θ) : Prop where
  primed : Primed e d.base
  works : d.Works
  pins : d.r = 0
  built : d.recipe.Built d.base d.n
  graft : d.plant = d.base.graft

@[expose, instance_reducible] public def makeCostumer : Costumer :=
  ⟨Primed, Staffed⟩

attribute [local instance] makeCostumer

public theorem sewingAPI : SewingAPI :=
  ⟨fun h => h.graft⟩

public theorem accessories : Accessories :=
  ⟨Primed.kit, Primed.dir, Primed.simple⟩

variable [Stage] [StoryAPI] [LatchAPI]

public theorem primedAPI : PrimedAPI where
  rendered h := h.fit.bare.rendered h.built
  keyed h := h.fit.latch.keyed
  stable h := h.st
  grand h := h.hall
  baffled h := h.pads.1
  shrouded h := h.pads.2

public theorem primer [BootAPI] [KeyReady] : Primer where
  prime {e} _ hs st := by
    obtain ⟨s, G, hs', st', hg⟩ := BootAPI.hall hs st
    have b := hs'.bare
    obtain ⟨_, h⟩ := b.exists_fitted
    obtain ⟨c, hk, kit, dir⟩ := KeyReady.exists_ready b.story h.latch.deck.cues.marks h.latch.keyed.tangent
    obtain ⟨d, simple, fit, st'', pads⟩ := BootAPI.baffle (b.fitted hk) st'
    exact ⟨_, fit, hs'.built, st'', ⟨G, hg⟩, pads, kit, dir, simple⟩

end

attribute [local instance] makeCostumer

/-! ## Return after tuning, staffing -/

variable {d : Desk e.θ} {x : Hy Feed} {y : Hy (Volts d.B)} {t : Hy (Shot e.θ d.n d.B)}
  {laser : Bool}

omit [SiteCore] [SiteData] [Tracks] in
lemma cold (f : d.Flow x y t) (hx : Ev x.Cold) : Ev t.Cold :=
  (f.cast.and hx).mono fun h => h.1.cold h.2

variable [Gear.Climate] [BackAPI]

lemma back (s : Fitted e laser d.base) (g : d.plant = d.base.graft)
    (f : d.Flow x y t) (hx : Ev x.Cold) :
    Return e laser d.base t.toConsole :=
  s.back f.close f.air (g ▸ f.site) (.inl (cold f hx))

lemma fitted (s : Fitted e laser d.base) (g : d.plant = d.base.graft)
    (f : d.Flow x y t) (hx : Ev x.Cold) (hy : Ev (y = 0)) :
    Ev (Fitted e laser t.toConsole) := by
  apply (back s g f hx).fitted (cold f hx)
  filter_upwards [f.cast, f.read, hy] with _ c r h
  rw [c.board]
  exact congrFun (r.trans h)

variable [DeskService]

section
variable [Hb.Skill]

lemma persist (s : Staffed e d) (f : d.Flow x y t) (hx : Ev x.Cold) (hy : Ev (y = 0))
    (hb : Ev (Page.Built e.θ t.tape)) {G} (hg : Grand e true d.base.site G) :
    Ev (Primed e t.toConsole ∧ Grand e true t.site G) := by
  have p := s.primed
  have b := back p.fit s.graft f hx
  have fit := fitted p.fit s.graft f hx hy
  filter_upwards [fit, hb, b.stable p.st, b.grand fit hg, b.pads p.pads, f.cast]
    with _ ft h st hall pads c
  refine ⟨⟨ft, h, st, ⟨_, hall⟩, pads, ?_, ?_, ?_⟩, hall⟩
  · rw [c.job, c.kit]
    exact p.kit
  · rw [c.device]
    exact p.dir
  · rw [c.period, c.damp]
    exact p.simple

omit [Gear.Climate] [BackAPI] in
lemma staff [DeskFill] {s : Console e.θ} (p : Primed e s) :
    ∃ d, Staffed e d ∧ d.base = s := by
  obtain ⟨d, rfl, w, b, g, pins⟩ := DeskFill.desk p.fit.latch p.built
  exact ⟨d, ⟨p, w, pins p.st, b, g⟩, rfl⟩

public theorem costumerAPI [DeskFill] [HeaderFace] : CostumerAPI where
  desk := staff
  gift h := by
    have hs := h.primed.fit.latch.deck.duet.story
    refine ⟨h.primed, h.works, h.pins, h.built, h.primed.pads.1, ?_, ?_⟩
    · exact ⟨_, hs.period⟩
    · rw [hs.rates]
      exact hs.posture.header.rates_s
  persist s f hx hb :=
    let ⟨_, hg⟩ := s.primed.hall
    (persist s f hx (.of_forall rfl) hb hg).mono And.left

end

/-! ## Stable dress -/

section
variable [Hb.Skill] [DeskMaker]
open Stab.Pure

def Sq (d : Desk e.θ) (s : Console e.θ) : Prop :=
  Square s.toTake s.cmd.rack (d.recipe.spool d.n) Fin.elim0

omit [BackAPI] in
lemma sq_base (s : Staffed e d) : Sq d d.base := by
  obtain ⟨p, h, -⟩ := (DeskMaker.equipped s.works).control
  have hex : ∃ p : Fin d.r → Probe e.θ d.n,
      Square d.base.toTake d.base.cmd.rack (d.recipe.spool d.n) p := ⟨p, h⟩
  rw [s.pins] at hex
  obtain ⟨q, hq⟩ := hex
  rw [Subsingleton.elim q Fin.elim0] at hq
  exact hq

variable [StateAPI] [PinAPI] [CircleAPI] [Green.Cold] [Green.Dichotomy]
  [PaletteAPI] [KeyAPI] [MR.IsoAPI]

lemma sq (s : Staffed e d) (f : d.Flow x y t) (hx : Ev x.Cold) :
    Ev (Sq d t.toConsole) := by
  have b := back s.primed.fit s.graft f hx
  have pal := s.primed.fit.latch.palette
  have lic := pal.arms.licensed
  have hu := MR.IsoAPI.small_approach (ui := t.u) (k := e.θ.S - 100)
    (by upar at pal.outline.live.valid.tower) lic.clean (by
      obtain ⟨w, h, hw⟩ := f.close.near.image
      exact ⟨w, h.mono fun hm => hm.1, hw⟩)
  have := Square.persists (sq_base s) b.limit s.primed.st lic hu s.built.wires
  filter_upwards [this, f.cast] with _ h c
  unfold Sq
  rw [c.rack]
  exact h

public theorem dressAPI [DeskAtelierAPI] [DeskFill] : DressAPI where
  dress {e} {_} {G} p hg R hr := by
    obtain ⟨d, s, rfl⟩ := staff p
    obtain ⟨a, U, V, he, c, -, hf⟩ := DeskAtelierAPI.make s.works s.built R hr
    let goal := fun x : View d.B =>
      (a.play x).Tuned (a.play x).cmd.rack ∧ (a.play x).Stable ∧ Sq d (a.play x).toConsole ∧
        (x.2 = 0 → Primed e (a.play x).toConsole ∧ Grand e true (a.play x).site G)
    have hg' (x : Hy (View d.B)) (hx : Near (𝓝 0) x) : Ev (goal x) := by
      have f := hf x hx
      have hc : Ev (a.feed d.base x.1).Cold := .of_forall c.cold
      have b := back p.fit s.graft f hc
      have hb : Ev (Page.Built e.θ (a.play x).tape) :=
        (hx.eventually (c.open_u.mem_nhds c.zero)).mono fun _ h => c.play_built h
      exact (b.tuned (cold f hc)).and ((b.stable p.st).and
        ((sq s f hc).and (ev_imp.mpr fun h => persist s f hc h hb hg)))
    obtain ⟨U', -, V', -, c', h⟩ := c.tighten goal hg'
    exact ⟨_, _, a, U', V',
      { chart := c'
        tuned hx := (h _ hx).1
        stable hx := (h _ hx).2.1
        primed hx := ((h _ hx).2.2.2 rfl).1
        square hx := by rw [he]; exact (h _ hx).2.2.1 },
      fun _ hx => ((h _ hx).2.2.2 rfl).2⟩

end

/-! ## Pre-stabilization nudges -/

omit [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Gear.Climate] [BackAPI] [DeskService] in
lemma from_cube {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k n : ℕ} {u : ℝ → F} {v : Hy (ℝ → F)}
    (hn : n + 1 ≤ k) (hu : (Gauge.ofNorm.cube k univ).mem u)
    (h : v - u ≺₀g[Gauge.ofNorm.cube k univ] 1) (x : ℝ) :
    TendsCAt n uf @v u x := by
  obtain ⟨c, hc⟩ := hu
  have hcd := (Ground.cube_contDiffOn (Gauge.cube_of_le hc hn)
    isOpen_univ).contDiffAt (x := x) univ_mem
  have hb := (Gauge.ofNorm_valid.cube k univ).evValid.little_one.mp h
  suffices ht : TendsCAt n uf (fun _ => v - u) 0 x by
    simpa using ht.add hcd.tendsCAt
  apply TendsCAt.of_tendsto_jnorm
  · filter_upwards [tendsto_fst.eventually (hb 1 one_pos)] with _ hz
    exact (Ground.cube_contDiffOn (Gauge.cube_of_le hz hn) isOpen_univ).contDiffAt univ_mem
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [tendsto_fst.eventually (hb _ (half_pos he))] with _ hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (jnorm_nonneg ..)]
    exact (Ground.cube_jnorm (Gauge.cube_of_le hz hn) isOpen_univ trivial).trans_lt (half_lt_self he)

variable [Stage] [StoryAPI] [LatchAPI]

open scoped Matrix.Norms.Elementwise in
omit [DeskService] in
lemma nudge (h : Fitted e false d.base) (g : d.plant = d.base.graft)
    (c : Hy Recipe)
    (f : d.Flow (d.base.center c) 0 t) (hc : d.base.Cold)
    (hb : Ev (Page.Built e.θ t.tape)) :
    Port.Nudge e d.base.toShow t.toShow := by
  have hx : Ev (d.base.center c).Cold := .of_forall hc
  have b := back h g f hx
  have fit := fitted h g f hx (.of_forall rfl)
  have play := h.latch.deck.duet.play
  refine ⟨(fit.and hb).mono (fun z => z.1.bare.rendered z.2), b.limit, b.strong,
    b.dirty.mono (fun z => z.subset), ?_, ?_, ?_, ?_⟩
  · filter_upwards [f.cast] with _ k
    rw [Take.setup, k.scene]
    exact subset_rfl
  · exact tendsto_const_nhds.congr' (f.cast.mono (fun k => k.rates.symm))
  · intro z _
    exact (Cyl.tendsCOn_back (WithTop.coe_le_coe.mpr le_top) b.tends .i z trivial).of_le
      (Nat.cast_le.mpr (by unfold Turf.display Turf.xt; upar at play.valid.tower))
  · intro z _
    have hn : e.θ.a + 30 + 1 ≤ e.θ.pitch := by
      unfold Turf.pitch Turf.sound Turf.cash
      upar at play.valid.tower
    exact (from_cube (v := t.slots) hn play.pitch (by
      obtain ⟨w, hw, he⟩ := f.close.near.image
      exact ⟨w, hw.mono fun hz => hz.2.1, he⟩) z).fst

variable [DeskFill] [DeskAtelierAPI]

omit [Gear.Climate] [BackAPI] [DeskAtelierAPI] in
lemma prepare {s} (r : Rendered e false s) :
    ∃ d : Desk e.θ, d.base.toShow = s ∧ Fitted e false d.base ∧
      d.plant = d.base.graft ∧ d.Works ∧ d.recipe.Built d.base d.n := by
  obtain ⟨c, h⟩ := r.bare.exists_fitted
  obtain ⟨d, he, w, b, g, -⟩ := DeskFill.desk h.latch r.built
  refine ⟨d, ?_, ?_, ?_, w, b⟩
  · rw [he]
  · rwa [he]
  · rwa [he]

public theorem changing : Changing where
  changeable r := by
    obtain ⟨d, rfl, h, g, w, b⟩ := prepare r
    refine ⟨d.base.cmd, d.n, d.B, h.latch.keyed, fun R hr => ?_⟩
    obtain ⟨a, U, V, -, c, -, hf⟩ := DeskAtelierAPI.make w b R hr
    refine ⟨a, U, V, c, fun p hp => ?_⟩
    have hx : Near (𝓝 (0 : View d.B)) (p, 0) := hp.prodMk_nhds tendsto_const_nhds
    exact nudge h g _ (hf (p, 0) hx) c.cold <|
      (hx.eventually (c.open_u.mem_nhds c.zero)).mono fun _ z => c.play_built z

public theorem markerAPI : Port.MarkerAPI where
  insert _ r := by
    obtain ⟨d, rfl, h, g, w, b⟩ := prepare r
    obtain ⟨R, hr, footprint⟩ := b.compact
    refine ⟨R, hr, fun p hp => ?_⟩
    obtain ⟨τ, ht⟩ := Ultra.exists_near (𝓝[>] (0 : ℝ))
    obtain ⟨shot, f, hb, he⟩ := DeskAtelierAPI.nudge w b p hp τ
      (near_zero_iff.mp (ht.mono_right nhdsWithin_le_nhds))
    have hc : d.base.Cold := ⟨h.latch.deck.cues.k, h.latch.keyed.slip, h.latch.keyed.tilt⟩
    refine ⟨_, nudge h g _ f hc hb, ?_⟩
    filter_upwards [he, ht.eventually self_mem_nhdsWithin] with i e hi
    refine ⟨τ, (mem_Ioi.mp hi).ne', ?_⟩
    rw [e, add_sub_cancel_left]
    exact (subset_tsupport _).trans (footprint ..)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Stab.Dressing.makeCostumer SmoothBranching.Stab.Dressing.sewingAPI SmoothBranching.Stab.Dressing.accessories
  SmoothBranching.Stab.Dressing.primedAPI SmoothBranching.Stab.Dressing.primer SmoothBranching.Stab.Dressing.costumerAPI
  SmoothBranching.Stab.Dressing.dressAPI SmoothBranching.Stab.Dressing.changing SmoothBranching.Stab.Dressing.markerAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Dressing
