module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Continuation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacLoader
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DressingRoom.DeskClearance
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskHem
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskMove
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskPose
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskSight
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabGearKeeper
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.CureAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBLease
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBPrep
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PhiApi
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.RankEncore
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.RankOcclusion
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamLoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.CuffAcross
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PlayFoundation
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DressingRoom

open scoped Names

open_stabilization_methods

/-!
# Station invariant: structure, renewal, repetition and closure

See `Story`, `Latch` and Xm. We instantiate the station invariant
`Bare` by the existence of a key making the station `Fitted`. We
show its compatibility with changes of key, establish the renewal
properties of the underlying analytic configuration (these don't
require the rank or site-good hypothesis), and prove the repeat /
setup-change steps used in calibration.

This file also supplies:

* Rough seed data for rendering from a good site (`makePoseAPI`).
* Promotion for playback moves, first without rank (`makeMoveAPI`),
  then with it (`makeBackAPI`).
* Persistence of the relevant clearance across both these moves
  and the laser step (`Reach.hem`, `makeHemAPI`).

The latter uses cable and bridge clearance from `Hem` at the seed
and checks uniformity by recentering in time and following the
sheets.

Moves themselves have strong continuity assumptions. A key
precedence in these moves: while we start at a good site, with renewal
available, we need not know whether the *new* site is good to establish
renewal. And we can first reach `Latch`, then use play rank to reobtain
cap regularity and the site properties. See sections on strong moves
(`land`: the geometry via `drift`; latching implies promotion) and
returning from a move (`back`: re-latching in the cold,
vanishing-output case).
This also lets the original rendering step reestablish the site
properties after establishing play rank, even though the seed is
still rough.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Cal Filter Set Branching.Ultra SmoothBranching.Ultra
open scoped ENat Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## The invariant -/

section

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks]

abbrev Installed (e : Env) (laser : Bool) (s : Show e.θ) : Prop :=
  ∃ c, Fitted e laser ⟨s, c⟩

@[instance_reducible] def makeStage : Stage where
  Bare := Installed
  Rendered e laser s := Installed e laser s ∧ Page.Built e.θ s.tape

attribute [local instance] makeStage

theorem makeLatchAPI [EncoreAPI] : @LatchAPI _ _ _ _ makeStage where
  bare {_ _ s} h := ⟨s.cmd, h⟩
  fitted h hk := by
    obtain ⟨_, hf⟩ := h
    exact ⟨⟨hf.latch.deck, hk, EncoreAPI.rekey hf.latch hk⟩, hf.good⟩
  exists_keyed h := by
    obtain ⟨c, hf⟩ := h
    exact ⟨c, hf.latch.keyed⟩

end

/-! ## Palette: renewal hypotheses -/

lemma dry {P : ℝ} {K : Set (V 3)} {w : Ha.Scene} {u}
    (h : w.Damped P u K) : Gear.Dry P K u (w.env u) := by
  obtain ⟨e, hp, hc, hd⟩ := h
  refine ⟨Ground.curry e, ?_, ?_⟩
  · intro t
    ext x : 1
    simpa [Ground.curry, ← tx_add] using hp (tx t x)
  · intro z hz
    rw [Ground.uncurry_curry, ← Ground.uncurry_j1]
    exact ⟨hc.contDiffAt, hd z hz⟩

lemma regular [Cusp.Engine] {θ : Turf} {s : Take θ} {k} (l : s.Live k)
    {z : V 4} (hz : sp z ∈ Gear.disk) :
    Bichar.Regular s.I z ∧ ContDiffAt ℝ 3 s.I z := by
  have cu := (l.smooth.of_le (show 3 ≤ _ from by unfold Turf.xt; upar at l.valid.tower)).at
    (mem_univ (z 0))
  have cd : ContDiffAt ℝ 3 s.I z := EAlg.Reduced.decode_cd cu
  have hg : EAlg.Reduced.Good (s.u.uncurry z) := l.studio.good _ _ hz
  exact ⟨⟨cd.of_le (by decide),
    (cu.continuousAt.eventually (EAlg.Reduced.isOpen_good.mem_nhds hg)).mono
      fun y hy => (EAlg.Reduced.sliced_decode _).mpr hy⟩, cd⟩

theorem makePaletteGearAPI [SiteCore] [SiteData] [Cusp.Engine] [HeaderFace]
    [Gear.Climate] [Gear.ClimateAPI] [Gear.KeeperAPI] : PaletteGearAPI where
  mellow {e _ s} h := by
    have l := h.outline.live
    have o := h.outline.story
    refine ⟨h.outline.cues.k, dry ?_, ?_⟩
    · rw [l.shrink]
      exact h.outline.shielded.west.damped
    have mount := h.keyed.mounted.mono (show keyhole ⊆ sp ⁻¹' Gear.disk from
      fun z (hz : rad (sp z) < 0.130) => hz.le.trans (by norm_num : (0.130 : ℝ) ≤ 0.133))
    have works := h.keyed.works
    rw [h.keyed.job] at mount works
    have hw : Gear.Warm e.θ s.P s.rates.κ s.red s.site.i s.cmd.rack := by
      have hκ : s.rates.κ = s.site.shell.κ := by
        rw [o.rates]
        exact o.posture.header.rates_κ
      have hr : s.red = s.site.shell.red 0 := o.seam
      rw [o.period, hκ, hr, Cmd.rack, h.keyed.job]
      exact Gear.KeeperAPI.build o.posture.header o.legit.design h.outline.cues.marks.geo
        (by upar at l.valid.tower) works mount
    -- Transfer from the site to the chamber representative through the closed disk.
    exact Gear.ClimateAPI.eqOn hw l.aligned.periodic_g
      (fun _ hz => (regular l hz).1) (fun _ hz => (regular l hz).2)
      (fun z hz => (o.mantle.i z hz).symm)

lemma iso_of_le {k k' : ℕ} {u : Ground (EAlg.Ten ℝ)}
    (hu : (Ground.Iso k univ).mem u) (hl : k' ≤ k) : (Ground.Iso k' univ).mem u := by
  obtain ⟨r, hr⟩ := hu
  exact ⟨r, Ground.Iso_of_le hr hl⟩

lemma profile {k j : ℕ} {u : Ground (EAlg.Ten ℝ)}
    (hu : (Ground.Iso k univ).mem u) (hp : u.Per univ) (hl : j + 1 ≤ k) :
    Ha.Profile j u := by
  obtain ⟨_, hi⟩ := iso_of_le hu hl
  exact ⟨contDiff_iff_contDiffAt.mpr fun _ =>
    (Ground.Iso_class hi isOpen_univ).at (mem_univ _), fun t => hp t (mem_univ _)⟩

lemma union_le {θ : Turf} {s : Run θ} {k k' : ℕ∞} {j j' : ℕ}
    (h : s.Union k j) (hk : k' ≤ k) (hj : j' ≤ j) : s.Union k' j' :=
  { h with
    cipher := { h.cipher with west := h.cipher.west.of_le hk, east := h.cipher.east.of_le hk }
    studio := { h.studio with setup := h.studio.setup.of_le hk }
    iso := iso_of_le h.iso hj }

lemma halls [Cusp.Engine] {θ : Turf} {s : Run θ} {k j₁ j₂} {j : ℕ}
    (h : s.Live k) (hi : (Ground.Iso j₁ univ).mem s.u) (hu : s.Union k j₂)
    (hk : (j : ℕ∞) ≤ k) (hl : j + 1 ≤ j₁) (hr : j + 1 ≤ j₂) :
    Ha.Cipher s.setup s.east j s.P ∧
    Ha.HallI s.setup s.u j s.P ∧ Ha.HallE s.east s.xi s.cap s.v j s.P :=
  let u := union_le hu hk le_rfl
  ⟨u.cipher, ⟨u.cipher.west, profile hi h.per hl, h.period, h.studio.good, h.studio.out⟩,
    ⟨u.studio, profile u.iso u.per hr, u.period⟩⟩

section

variable [SiteCore] [SiteData] [Cusp.Engine] {e : Env} {laser : Bool} {s : Show e.θ}

lemma outline (h : Decking e laser s) : Outline e laser s :=
  let p := h.duet.play
  ⟨h.duet.story, p.toLive.of_le le_top,
    iso_of_le p.sound (by unfold Turf.sound; upar at p.valid.tower),
    fun t _ hx => p.zero t hx,
    union_le h.duet.union le_top (by unfold Turf.pitch Turf.sound Turf.cash; upar at p.valid.tower),
    h.duet.shielded, h.cues⟩

lemma fort (h : Outline e laser s) :
    Ha.Fort e.θ s.setup s.east s.xi s.cap s.u s.v (e.θ.S * 90 / 100 : ℕ) s.P := by
  have hj : e.θ.S * 90 / 100 + 1 ≤ e.θ.palette := by upar at h.live.valid.tower
  obtain ⟨c, i, v⟩ := halls h.live h.iso h.union (Nat.cast_le.mpr ((Nat.le_succ _).trans hj)) hj hj
  refine ⟨c, i, v, h.shielded.west, h.shielded.east, ?_, h.union.pairing, h.cues.muted⟩
  intro t x hx
  have he := h.solves t x hx
  rw [Take.F, h.cues.k, He.Damp.op_off, add_zero, h.live.shrink] at he
  exact he

variable [Tracks] [Gear.Climate] [PaletteGearAPI] [LoaderAPI] [PhiAPI] [Take.Loom]

lemma bright (h : Decking e laser s) {c : Cmd} (hk : Keyed e s.site c) :
    s.Ready ∧ s.Golden := by
  have hp : Palette e laser ⟨s, c⟩ := ⟨outline h, hk⟩
  obtain ⟨p, _, hl⟩ := hp.mellow.exists_loaded (h.duet.play.toLive.of_le le_top)
  have hc : Check p s.toTake := ⟨_, hl.base⟩
  exact ⟨Take.Loom.ready h.duet.play hc, PhiAPI.golden hc h.duet.play⟩

theorem makePaletteAPI : PaletteAPI where
  outline := outline
  fort := fort
  ready h k := (bright h k).1
  golden h k := (bright h k).2

end

/-! ## Repetition at positive multiples -/

section

variable {θ : Turf} {n : ℕ}

lemma union_rep {s : Run θ} {k j} (h : s.Union k j) (hn : 0 < n) : (s.rep n).Union k j :=
  { h with
    cipher := { h.cipher with west := h.cipher.west.repeat hn, east := h.cipher.east.repeat hn }
    studio := { h.studio with
      setup := h.studio.setup.repeat hn
      valid := h.studio.valid.repeat h.studio.setup.periodic _ }
    period := h.period.nat_mul n }

variable [Cusp.Engine] [Frame.ReadingAPI] {s : Take θ}

lemma live_rep {k} (h : s.Live k) (hn : 0 < n) : (s.rep n).Live k := by
  have a := h.aligned.facts.nsmul hn
  rw [nsmul_eq_mul] at a
  refine { h with
    one := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) h.one
    studio := { h.studio with
      setup := h.studio.setup.repeat hn
      periodic := h.studio.periodic.repeat hn
      damp := { h.studio.damp with pp := h.studio.damp.pp.nat_mul n } }
    periodic := ⟨h.periodic.s.nat_mul n, h.periodic.u.nat_mul n, h.periodic.q.nat_mul n⟩
    damped := ?_
    aligned := a
    red := a.facts.red }
  obtain ⟨e, hp, hd⟩ := h.damped
  refine ⟨e, ?_, hd⟩
  rw [Take.rep_P, ← smul_zero (n : ℝ), tx_smul, Nat.cast_smul_eq_nsmul]
  exact hp.nsmul n

lemma on_rep [Cusp.EmitAPI] (h : s.On) (hn : 0 < n) : (s.rep n).On := by
  obtain ⟨R, hr, ht⟩ := h.tape
  -- Folding is exact at the played inputs.
  have hc : (s.rep n).cusp = s.cusp := by
    funext t
    have hh := Cusp.EmitAPI.play_fold h.valid h.toLive.pos hn (Cusp.fed_const hr ht)
      (h.reg.toWell.view (mem_univ t))
    rw [Cusp.fold_const] at hh
    exact hh
  refine ⟨⟨live_rep h.toLive hn, ?_⟩, h.eqn, h.sound, h.pitch, ?_⟩
  · obtain ⟨S, hs, hf⟩ := Cusp.fold_in θ s.P s.rates n hr
    have hh := hf (fun _ => s.tape) (fun _ => ht) 0
    rw [Cusp.fold_const] at hh
    exact ⟨S, hs, hh⟩
  · rw [Take.rem, hc]
    exact h.crown

end

section

variable [SiteCore] [SiteData] {e : Env} {laser : Bool} {s : Show e.θ}

/-- Enough representative regularity for job operations. -/
lemma job_cd (h : Story e laser s) : Cyl.IsCd (e.job s.site.P).loss s.site.g := by
  apply h.display.of_le
  rw [h.legit.job_loss, Nat.cast_le]
  unfold Turf.display Turf.xt
  upar at h.legit.farm.turf.tower

variable [Cusp.Engine] [Tracks] [SiteContinuation]

lemma post (hs : Installed e laser s) : Installed e true s := by
  obtain ⟨c, ⟨⟨⟨d, q⟩, hk, hp⟩, hg⟩⟩ := hs
  refine ⟨c, ⟨⟨⟨{ d with story := { d.story with posture := hg.post.posture } },
    { q with hem := { q.hem with laid := ?_ } }⟩, hk, hp⟩, hg.post⟩⟩
  exact { q.hem.laid with rails := by simp }

variable [SiteAssets] [HeaderFace] [Frame.ReadingAPI] [Cusp.EmitAPI]
  [KeyAPI] [EncoreAPI]

lemma rep (hs : Installed e laser s) {n : ℕ} (hn : 0 < n) :
    Installed e laser (s.rep n) := by
  obtain ⟨c, hf⟩ := hs
  have d := hf.latch.deck.duet
  have q := hf.latch.deck.cues
  have hg := hf.good.rep (job_cd d.story) hn
  -- Turn the configuration at the new period back into a deck.
  have hs' : Story e laser (s.rep n) := by
    have ha := d.story.aligned.facts.nsmul hn
    rw [nsmul_eq_mul] at ha
    refine ⟨d.story.legit, d.story.cap, ?_, hg.posture, d.story.display, d.story.mantle,
      d.story.seam, d.story.rates.trans (hf.good.posture.header.rep_rates _ hn).symm, ha⟩
    change n * s.P = (s.site.shell.rep n).P
    rw [Shell.rep_P]
    exact congrArg _ d.story.period
  have hdeck : Decking e laser (s.rep n) := by
    refine ⟨⟨hs', on_rep d.play hn, union_rep d.union hn,
      ⟨d.shielded.west.repeat hn, d.shielded.east.repeat hn⟩⟩,
      ⟨q.k, q.muted, ?_, hg.marks⟩⟩
    have l := q.hem.laid
    exact ⟨⟨l.inside, l.rails, l.east⟩, q.hem.rational, q.hem.tube⟩
  -- Mount a fresh key and use persistence of play rank.
  have ht := d.story.legit.license.repeatable d.story.grade hf.latch.keyed.east.supports hn
  obtain ⟨c', hk⟩ := KeyAPI.exists_keyed hs' hg.marks ht
  exact ⟨c', ⟨⟨hdeck, hk, EncoreAPI.rep hf.latch hn hdeck hk⟩, hg⟩⟩

attribute [local instance] makeStage

theorem makeStoryAPI : @StoryAPI _ _ makeStage where
  story := fun ⟨_, h⟩ => h.latch.deck.duet.story
  hem := fun ⟨_, h⟩ => h.latch.deck.cues.hem
  good := fun ⟨_, h⟩ => h.good
  k := fun ⟨_, h⟩ => h.latch.deck.cues.k
  rendered := Iff.rfl
  post := post
  rep h hn := rep h hn
  rep_rendered := fun ⟨h, hb⟩ hn => ⟨rep h hn, Cusp.repeatPage_built _ _ _ _ hb⟩

end

open SmoothBranching.Bichar

lemma keypath [SiteCore] [HeaderFace] [Hb.EndAPI] {e : Env} {laser : Bool} {s : Site}
    (d : Display e laser s) {n} (hn : n ∈ e.circuit.nodes) (t) :
    Through s.i keyhole 0 (s.program.bridge n) t :=
  ⟨(d.dag.closedRay hn).complete t, fun u _ => lt_trans (sub_neg.mp (d.dag.inside n hn u))
    (lt_trans (d.header.front.band _ _).2 (by norm_num : (0.104 : ℝ) < 0.130))⟩

/-! ## Clearance under weak changes

We measure slot and bridge errors at hyperreal times and let the
new cables approach the old ones from arbitrarily many periods away.
A point of a cable is moved back to the initial period; there the
upper control of loci works. The gaps have good limits by sheet
tracking (inside the band we don't even need continuity at the origin).
Later we'll see that the same tests are available in the strong
closure step.
-/

open SmoothBranching.Bichar SmoothBranching.Geometry

lemma window {P : ℝ} (h : 0 < P) (b : Hy ℝ) :
    ∃ (n : Hy ℤ) (d : ℝ), Near (𝓝 d) (b - n * P) := by
  have he : Ev (∃ n : ℤ, b - n * P ∈ Icc 0 P) :=
    .of_forall (by
      intro
      obtain ⟨n, hn⟩ := (existsUnique_sub_zsmul_mem_Ico h b 0).exists
      rw [zsmul_eq_mul, zero_add] at hn
      exact ⟨n, Ico_subset_Icc_self hn⟩)
  obtain ⟨n, hn⟩ := ev_exists.mp he
  obtain ⟨d, _, hd⟩ := isCompact_Icc.exists_near hn
  exact ⟨n, d, hd⟩

lemma gap_near {h : Hy Sheet} {g : Sheet} {z : Hy (V 4)} {w : Hy ℝ}
    (ht : Sheet.Tracks 0 h w g) {d : ℝ} {x : V 3}
    (hd : Near (𝓝 d) (z 0 - w)) (hx : Near (𝓝 x) (sp z)) (hne : x ≠ 0) :
    Near (𝓝 (g.gap (tx d x))) (h.gap z) := by
  unfold Sheet.gap
  rw [RadGraph.gap_tx]
  change Near _ (rad (sp z) - (h.state (z 0, angle (sp z))).1)
  have ha := hx.map_nhds (contDiffAt_angle (k := 0) hne).continuousAt
  have hp := (ht (d, angle x) (rad_angle x)).near (hd.prodMk ha)
  refine (hx.map_nhds continuous_rad.continuousAt).sub (hp.fst.congr ?_)
  apply Ev.of_forall
  intro
  simp [Sheet.shift]

lemma inside [SiteCore] [HeaderFace]
    {φ : Farm} {s : Shell} {t : Hy Shell} {r} {c ci : Hy Corr}
    (h : HeaderLimit φ r t c ci s)
    {z : Hy (V 4)} {n : Hy ℤ} {d : ℝ} {x : V 3}
    (hd : Near (𝓝 d) (z 0 - n * s.P)) (hx : Near (𝓝 x) (sp z))
    (he : s.sheet.gap (tx d x) < 0) :
    Ev (t.sheet.gap z < 0) := by
  by_cases hx0 : x = 0
  · have hv : Ev (rad (sp z) < 0.0995) :=
      (hx.map_nhds continuous_rad.continuousAt).ev_lt (.const _)
        (by rw [hx0, rad_zero]; norm_num)
    exact (hv.and h.header).mono fun ⟨hv, hh⟩ =>
      sub_neg.mpr (hv.trans (hh.front.band _ _).1)
  · exact (gap_near (h.tracking.seam n).ordinary hd hx hx0).ev_lt (.const _) he

def ZoomWire (s : Ha.Setup) (t : Hy Ha.Setup) : Prop :=
  ∀ ε > 0, Ev (t.locus ⊆ Metric.thickening ε s.locus)

namespace ZoomWire

lemma of_approx {s : Ha.Setup} {t : Hy Ha.Setup} {k} (h : Ha.Setup.Approx k s t) :
    ZoomWire s t :=
  fun ε hε => (h.upper ε hε).mono fun hu => hu.locus

lemma of_eq {s : Ha.Setup} {t : Hy Ha.Setup} (h : Ev (t = s)) : ZoomWire s t :=
  fun ε hε => h.mono fun he => by beta_reduce; rw [he]; exact Metric.self_subset_thickening hε _

lemma locate {s : Ha.Setup} {t : Hy Ha.Setup} {P : ℝ}
    (h : ZoomWire s t) (hc : IsClosed s.locus) (hp : 0 < P)
    (ht : Ev (t.Periodic P)) {z : Hy (V 4)}
    (hz : Ev (z ∈ t.locus)) (hb : Ev (rad (sp z) ≤ 1)) :
    ∃ (n : Hy ℤ) (d : ℝ) (x : V 3), Near (𝓝 d) (z 0 - n * P) ∧ Near (𝓝 x) (sp z) ∧
      tx d x ∈ s.locus := by
  obtain ⟨n, d, hd⟩ := window hp (z 0)
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : V 3) 1).exists_near (x := sp z)
    (hb.mono fun hb => by simpa using (norm_le_rad _).trans hb)
  refine ⟨n, d, x, hd, hx, ?_⟩
  have hw : Near (𝓝 (tx d x)) (tx (z 0 - n * P) (sp z)) :=
    (hd.prodMk hx).map_nhds (txCLE 3).continuous.continuousAt
  have hz' : Ev (tx (z 0 - n * P) (sp z) ∈ t.locus) :=
    (ht.and hz).mono fun ⟨ht, hz⟩ => by
      apply (ht.locus n).mp
      simpa [← tx_add] using hz
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  apply (ev_const).mp
  have h2 := half_pos hε
  refine ((hw.mem (Metric.ball_mem_nhds _ h2)).and
    (hz'.and (h _ h2))).mono fun ⟨hn, hz', h⟩ => ?_
  obtain ⟨y, hy, hb⟩ := Metric.mem_thickening_iff.mp (h hz')
  exact ⟨y, hy, (dist_triangle _ _ _).trans_lt
    ((add_lt_add ((dist_comm ..).trans_lt hn) hb).trans_eq (add_halves ε))⟩

end ZoomWire

section

variable [SiteCore] [SiteData] [Cusp.Engine]

structure Reach (e : Env) (laser : Bool) (s : Show e.θ) (t : Hy (Show e.θ)) : Prop where
  seed : Outline e laser s
  good : SiteGood e laser s.site
  limit : ∃ r c ci, HeaderLimit e.farm r t.site.shell c ci s.site.shell
  cipher : Ev (Ha.Cipher t.setup t.east ⊤ s.site.P)
  west : ZoomWire s.setup t.setup
  east : ZoomWire s.east t.east
  slots (b : Hy ℝ) : ‖(t.slots b).1 - (s.slots b).1‖ ≺₀ 1
  points : ∀ n ∈ e.circuit.nodes, ∀ b : Hy ℝ,
    ‖(pRay t.site.i 0 (t.site.program.bridge n) b).1 -
      (pRay s.site.i 0 (s.site.program.bridge n) b).1‖ ≺₀ 1
  cut : Ev (t.cut = s.cut)

variable {e : Env} {laser : Bool} {s : Show e.θ} {t : Hy (Show e.θ)}

lemma Reach.laid [HeaderFace] [HeaderWeak] (h : Reach e laser s t) :
    Ev (Laid e laser t.site t.setup t.east) := by
  have hp : 0 < s.site.P := h.seed.story.period ▸ h.seed.live.pos
  obtain ⟨_, _, _, hl⟩ := h.limit
  have l := h.seed.cues.hem.laid
  have hw : Ev (∀ z ∈ t.setup.locus,
      t.site.shell.sheet.gap z < 0 ∧ (laser = false → sp z ∉ e.safety.rails)) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨_, _, hc⟩ := h.seed.union.cipher.west.timed
    obtain ⟨n, d, x, hd, hx, hy⟩ := h.west.locate hc.isClosed_locus hp
      (h.cipher.mono fun k => k.west.periodic) hz
      ((h.cipher.and hz).mono fun ⟨k, hz⟩ =>
        (show rad (sp z) < 0.120 from k.west.supp hz).le.trans (by norm_num))
    refine Ev.and ?_ (ev_imp.mpr fun hf => ?_)
    · exact inside hl hd hx (l.inside _ hy)
    · exact hx.open e.safety.rails.finite_toSet.isClosed.isOpen_compl
        (show x ∉ e.safety.rails by simpa using l.rails (ev_const.mp hf) _ hy)
  have he : Ev (∀ z ∈ t.east.locus, t.site.shell.rev.sheet.gap (Cyl.revT z) < 0) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨_, _, hc⟩ := h.seed.union.cipher.east.timed
    obtain ⟨n, d, x, hd, hx, hy⟩ := h.east.locate hc.isClosed_locus hp
      (h.cipher.mono fun k => k.east.periodic) hz
      ((h.cipher.and hz).mono fun ⟨k, hz⟩ =>
        ((lt_radF_iff (by norm_num) (by norm_num)).mp (k.east.supp hz).1).le.trans
          (by norm_num [rflip]))
    obtain ⟨_, _, hr⟩ := hl.rev
    refine inside hr (n := -n) (x := x) (d := -d) ?_ ?_ (by simpa using l.east _ hy)
    · simpa only [Cyl.revT_zero, Int.cast_neg, neg_mul, neg_sub_neg, neg_sub,
        Shell.rev_P] using! hd.neg
    · simpa
  exact (hw.and he).mono fun ⟨hw, he⟩ =>
    ⟨fun z hz => (hw z hz).1, fun hf z hz => (hw z hz).2 hf, he⟩

section
omit [SiteCore] [SiteData] [Cusp.Engine]

lemma slide {α : Type} [TopologicalSpace α] {f : ℝ → α} {P} (hp : Function.Periodic f P)
    {n : Hy ℤ} {b : Hy ℝ} {d} (hd : Near (𝓝 d) (b - n * P)) (hc : ContinuousAt f d) :
    Near (𝓝 (f d)) (f b) :=
  (hd.map_nhds hc).congr (.of_forall (by
    intro
    simpa [zsmul_eq_mul, sub_eq_add_neg] using hp.zsmul (-n) b))

lemma slight {E : Type} [SeminormedAddCommGroup E] {x y : Hy E} {z : E} (hx : Near (𝓝 z) x)
    (hy : ‖y - x‖ ≺₀ 1) : Near (𝓝 z) y :=
  hx.trans_dist ((near_zero_iff.mpr (little_one_iff.mp hy)).congr
    (.of_forall (dist_eq_norm' _ _).symm))

end

omit [Cusp.Engine] in
lemma center_near [Frame.ReadingAPI] (hs : Story e laser s)
    {n : Hy ℤ} {b : Hy ℝ} {d} (hd : Near (𝓝 d) (b - n * s.site.P))
    (hf : ‖(t.slots b).1 - (s.slots b).1‖ ≺₀ 1)
    {x : Hy (V 3)} {y} (hx : Near (𝓝 y) x) :
    Near (𝓝 ((s.slots d).1.X y)) ((t.slots b).1.X x) := by
  rw [← hs.period] at hd
  exact ((slight (slide hs.aligned.periodic hd hs.aligned.facts.cd.continuous.continuousAt)
    hf).prodMk hx).map_nhds
    (Frame.Slot.cd_X (k := 0) contDiffAt_fst contDiffAt_snd).continuousAt

omit [Cusp.Engine] in
lemma tips [Frame.ReadingAPI] [TipAPI] (hs : Story e laser s)
    (hf : ∀ b : Hy ℝ, ‖(t.slots b).1 - (s.slots b).1‖ ≺₀ 1) :
    Ev t.Tip := by
  refine ev_forall.mpr fun b => ?_
  obtain ⟨n, d, hd⟩ := window (hs.period ▸ hs.aligned.pos : 0 < s.site.P) b
  have h := center_near hs hd (hf b) (.const 0)
  exact Ev.and ((h.map_nhds continuous_rad.continuousAt).open isOpen_Ioo (hs.tip d).1)
    ((h.apply 0).ev_pos (hs.tip d).2)

lemma Reach.hem [HeaderFace] [HeaderWeak] [Frame.ReadingAPI] [SiteAssets] [Hb.EndAPI]
    (h : Reach e laser s t) : Ev (Hem e laser t) := by
  have hp : 0 < s.site.P := h.seed.story.period ▸ h.seed.live.pos
  have ht : Ev (∀ n ∈ e.circuit.nodes, ∀ b x, ‖x‖ ≤ s.cut →
      (pRay t.site.i 0 (t.site.program.bridge n) b).1 ≠ (t.slots b).1.X x) := by
    apply (eventually_all_finset _).mpr
    intro n hn
    refine ev_forall.mpr fun b => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨m, d, hd⟩ := window hp b
    obtain ⟨y, hy⟩ := exists_near_of_norm_le hx
    have c := h.good.display.dag.closedRay hn
    have near := (slide c.periodic_ray hd (c.complete d).deriv.continuousAt).fst
    exact (slight near (h.points n hn b)).ev_ne
      (center_near h.seed.story hd (h.slots b) hy)
      (h.seed.cues.hem.tube n hn d y (hy.norm.le (.const _) hx))
  exact (h.laid.and (h.cut.and ht)).mono fun ⟨hl, hc, ht⟩ =>
    ⟨hl, by rw [hc]; exact h.seed.cues.hem.rational, by rw [hc]; exact ht⟩

theorem makeHemAPI [Tracks] [HeaderWeak] [Stab.Stage] [Frame.ReadingAPI] [TipAPI] [HeaderFace]
    [SiteAssets] [Hb.EndAPI] [StoryAPI] [LatchAPI] : HemAPI where
  tips := tips
  laser hs hl hd hf hb := by
    have h := hs.post
    have hc := h.deck.duet.union.cipher
    rw [h.story.period] at hc
    exact Reach.hem ⟨outline h.deck, h.good, ⟨_, _, _, hl⟩,
      hd.mono (fun ⟨hw, he, _⟩ => by rw [hw, he]; exact hc),
      .of_eq (hd.mono fun h => h.1),
      .of_eq (hd.mono fun h => h.2.1), hf, hb,
      hd.mono fun h => h.2.2⟩

end

/-! ## Clearance for strong moves -/

lemma points [SiteCore] [SiteData] [KeyAPI] [Hb.EndAPI] [HeaderFace]
    {e : Env} {laser : Bool} {s : Site} {t : Hy (Show e.θ)}
    (h : StrongSite e uf (fun _ => t.site) s)
    (d : Display e laser s) (ho : Ev (Story e laser t)) (hm : Ev (SiteMarks e t.site)) :
    ∀ n ∈ e.circuit.nodes, ∀ b : Hy ℝ,
      ‖(pRay t.site.i 0 (t.site.program.bridge n) b).1 -
       (pRay s.i 0 (s.program.bridge n) b).1‖ ≺₀ 1 := by
  intro n hn b
  have c := d.dag.closedRay hn
  obtain ⟨k, a, ha⟩ := window c.pos b
  have hu (z) : TendsCAt (1 + 1) uf (fun _ => t.site.i) s.i z := by
    refine (h.shell.chamber_i z (mem_univ _)).of_le ?_
    exact_mod_cast show 1 + 1 ≤ e.farm.j from by upar at d.header.farm.turf.tower
  have hr (z) (hz : z ∈ keyhole) :
      ∀ᶠ y in uf ×ˢ 𝓝 z, Regular ((@t y.1).site.i) y.2 := by
    have hx : IsOpen keyhole := isOpen_lt (continuous_rad.comp continuous_sp) continuous_const
    refine ((tendsto_fst.eventually ho).and
      (tendsto_snd.eventually (hx.mem_nhds hz))).mono fun y ⟨ho, hm⟩ => ?_
    exact (ho.cover.metricI _ hm).1.congr (ho.cover.agreeI _ hm)
  have hy := ((c.complete a).tends le_rfl (by decide) (fun _ _ => hu _)
    (fun u hu => hr _ ((keypath d hn a).2 u hu))).1
  have ht : Near (𝓝 (Bichar.ray s.i 0 (s.program.bridge n) a))
      (Bichar.ray t.site.i 0 (t.site.program.bridge n) b) := by
    have hb : Near (𝓝 (s.program.bridge n)) (t.site.program.bridge n) :=
      (Hb.Program.tendsto_iff.mp h.program).2.1 _
    refine (hy.near ((Near.const 0).prodMk (hb.prodMk ha))).congr ?_
    refine (hm.and h.shell.same_P).mono fun ⟨hm, hp⟩ => ?_
    have per := (hm.geo.dag.closedRay hn).periodic_ray
    rw [show t.site.P = s.P from hp] at per
    simpa [inputs, zsmul_eq_mul, sub_eq_add_neg] using per.zsmul (-k) b
  have hs := slide c.periodic_ray ha (c.complete a).deriv.continuousAt
  have h0 := (ht.fst.sub hs.fst).norm
  rw [sub_self, norm_zero] at h0
  exact little_one_iff.mpr (near_zero_iff.mp h0)

lemma motion_hem [SiteCore] [SiteData] [Cusp.Engine] [HeaderFace]
    [HeaderWeak] [SiteAssets] [Frame.ReadingAPI] [KeyAPI] [Hb.EndAPI]
    {e : Env} {laser : Bool} {s : Console e.θ} {t : Hy (Console e.θ)}
    (h : Motion e laser s t)
    (hs : StrongSite e uf (fun _ => t.site) s.site)
    (ho : Ev (Story e laser t.toShow))
    (hm : Ev (SiteMarks e t.site)) :
    Ev (Hem e laser t.toShow) := by
  have hl := HeaderWeak.strongLimit h.good.posture.header hs.shell
  refine Reach.hem ⟨h.palette.outline, h.good, ⟨_, _, _, hl⟩, ?_,
    .of_approx h.west, .of_approx h.east,
    h.slots, points hs h.good.display ho hm, h.cut⟩
  exact (h.period.and h.union).mono fun ⟨hp, hu⟩ =>
    hp.trans h.palette.outline.story.period ▸ hu.cipher

/-! ## Preparing the rendering seed

Assemble the initial, rough I/E configuration from a high-regularity
site. Read the frame on the physical metric and cast its other slots on
the chamber data; put the footprint in a sufficiently small tube.
Keep both the PB stability hypotheses and high-regularity constraint
solvability for use in rendering.
-/

section

open Branching.EAlg SmoothBranching.EAlg

lemma fits [Ha.PanelAPI] [Ground.RegAPI] {u : Ground (Ten ℝ)}
    (hc : Ha.CanonI u) (hu : (Ground.Iso 8 univ).mem u) (hp : u.Per univ) :
    Ha.shopI.FitsOn univ u := by
  obtain ⟨_, hu⟩ := hu
  obtain ⟨_, _, w⟩ := Ground.RegAPI.Rg_ws (E := Ten ℝ) 5
  have hh := w (j := 2) (Ground.Iso_rg hu le_rfl) hp
  norm_num at hh
  exact (Phi.canon_of_cut Ha.PanelAPI.goodI.out hh hc).2

section

variable [SiteCore] [HeaderFace] [Frame.ReadingAPI] {e : Env} {s : Site}

lemma path_frame (h : Header e.farm (cap false) s.shell)
    (hc : Cyl.IsCd (e.θ.a + 2 : ℕ) s.g) :
    ∃ F, Frame.Aligned s.P s.i (s.shell.rates e.θ.a) (F : ℝ → Frame.Slot e.θ.a) ∧
      Frame.seam F = s.shell.red 0 := by
  have hr : Frame.RayReg s.P s.i (s.shell.red 0) (e.θ.a + 2 : ℕ) :=
    fun _ _ => (Cyl.contDiff_back (WithTop.coe_le_coe.mpr le_top) (g := s.g)
      (fun _ hx => (hc.contDiffAt hx).contDiffWithinAt) .i).contDiffAt
  have hf := h.frame_red.facts.slots hr Frame.unitNorms_OK
  exact ⟨_, hf.1, hf.2.1⟩

def Safe (e : Env) (s : Site) (west : Ha.Setup) (b : ℝ) (x : V 3) : Prop :=
  rad x < 0.12 ∧ tx b x ∉ west.locus ∧ ∀ n ∈ e.circuit.nodes,
    (pRay s.i 0 (s.program.bridge n) b).1 ≠ x

lemma room [Hb.EndAPI] (d : Display e false s) {west : Ha.Setup}
    (hc : IsClosed west.locus) (hp : west.Periodic s.P)
    (hw : ∀ z ∈ west.locus, s.shell.sheet.gap z < 0)
    {F : ℝ → Frame.Slot e.θ.a}
    (ha : Frame.Aligned s.P s.i (s.shell.rates e.θ.a) F) (he : Frame.seam F = s.shell.red 0) :
    ∃ c : ℚ, 0 < (c : ℝ) ∧ ∀ b y, ‖y‖ ≤ c → Safe e s west b ((F b).X y) := by
  have red (b) : Safe e s west b ((F b).X 0) := by
    rw [center d.header ha he]
    have hg : s.shell.sheet.gap (tx b (s.shell.red b).1) = 0 :=
      d.header.pole.valid.gap_pt b (s.shell.src b)
    exact ⟨(src_tip d.header b).1.2.trans (by norm_num), fun hz => (hw _ hz).ne hg,
      fun n hn he => (d.dag.inside n hn b).ne (by rw [he, hg])⟩
  let X (p : ℝ × V 3) := (F p.1).X p.2
  have cx : Continuous X := continuous_iff_continuousAt.mpr fun _ =>
    (Frame.Slot.cd_X (ha.facts.cd.comp contDiff_fst).contDiffAt contDiffAt_snd).continuousAt
  have ho : IsOpen {p | Safe e s west p.1 (X p)} := by
    unfold Safe
    rw [ofPred_and, ofPred_and, ofPred_forall]
    refine (isOpen_lt (continuous_rad.comp cx) continuous_const).inter
      ((hc.isOpen_compl.preimage ((txCLE _).continuous.comp (continuous_fst.prodMk cx))).inter ?_)
    simp only [ofPred_forall]
    refine isOpen_biInter_finset fun n hn => isOpen_ne_fun ?_ cx
    exact (continuous_iff_continuousAt.mpr fun b =>
      ((d.dag.closedRay hn).complete b).deriv.continuousAt.fst).comp continuous_fst
  obtain ⟨u, v, _, hv, h1, h2, h⟩ := generalized_tube_lemma
    (isCompact_Icc (a := 0) (b := s.P)) (isCompact_singleton (x := (0 : V 3))) ho
    (by rintro ⟨b, y⟩ ⟨_, rfl⟩; exact red _)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (h2 (mem_singleton _)))
  obtain ⟨c, hc, hce⟩ := exists_rat_btwn hε
  refine ⟨c, hc, fun b y hy => ?_⟩
  obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hp.pos b 0).exists
  rw [zero_add] at hk
  have hs : Safe e s west (b + k • s.P) ((F (b + k • s.P)).X y) := by
    have hh := @h (b + k • s.P, y)
      ⟨h1 (Ico_subset_Icc_self hk), hb (by simpa using hy.trans_lt hce)⟩
    exact hh
  rw [ha.periodic.zsmul] at hs
  refine ⟨hs.1, fun hz => hs.2.1 ?_, fun n hn => ?_⟩
  · simpa [← tx_add, zsmul_eq_mul] using (hp.locus k).mpr hz
  · simpa only [((d.dag.closedRay hn).periodic_pRay.zsmul k b)] using hs.2.2 n hn

end

lemma damp_tip {θ : Turf} {p : ℝ} {w : Ha.Setup}
    (i : Cusp.Input θ) (he : i.s = w.localS)
    (hd : w.shrink.Damped p i.u Ha.ki)
    (h : ∀ t, sp (i.tip t) ∈ Ha.ki ∧ i.tip t ∉ w.locus) :
    i.Damped p := by
  obtain ⟨e, hp, hc, hd⟩ := hd
  refine ⟨e, hp, fun t => ⟨hc.contDiffAt, ?_⟩⟩
  let z := i.tip t
  have h0 : z ∉ w.shrink.senders := by
    rw [Ha.Setup.shrink_senders]; exact fun hz => (h t).2 (Or.inr hz)
  have hz : sp z ∈ Ha.cube := by
    rw [Ha.cube, Metric.mem_closedBall, dist_zero_right]
    exact ((norm_le_rad _).trans (show rad (sp z) ≤ 0.133 from (h t).1)).trans (by norm_num)
  have hj : w.shrink.paint.dell.j1.uncurry z = (Pi.single 0 (-2), 0) := by
    rw [Ground.uncurry_j1]
    change WJ.j1 (fun _ => Pi.single 0 (2 * -1)) z = _
    simp [WJ.j1]
    exact funext fun _ => pd_const _
  have heq : (w.shrink.env i.u).uncurry z = i.env z := by
    refine (Ha.Doctrine.env_outside _ i.u hz h0).eq_of_nhds.trans ?_
    change (_, w.shrink.paint.dell.j1.uncurry z, _, _) = _
    rw [hj, Cusp.Input.env, he, ← Ground.uncurry_j1]
    rfl
  have hc' : (w.shrink.C i.u).uncurry z = i.constraint z := by
    rw [Cusp.Input.constraint, ← heq, ← Ground.uncurry_j1]
    rfl
  have hm := hd z (h t).1
  rw [hc', heq] at hm
  exact hm

lemma profile_class {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k j : ℕ}
    {u : Ground E} (h : Ha.Profile k u) (hle : j ≤ k) :
    u.Class j univ :=
  fun _ _ _ => h.cd.contDiffAt.of_le (by exact_mod_cast hle)

lemma studio {w : Ha.Setup} {u : Ground (Ten ℝ)} {k P}
    (h : Ha.HallI w u k P) : Ha.StudioI w.shrink 0 0 u k P := by
  obtain ⟨_, hp, ht⟩ := h.setup.timed
  refine ⟨h.setup, Ha.Paint.basic_smooth _, h.setup.periodic.shrink, ⟨_, hp, ht.shrink⟩, ?_,
    He.Damp.zero_good _, ?_, Or.inl rfl, h.good, h.out⟩
  · change Ha.footprint 0 ⊆ _
    rw [Ha.footprint_zero]
    exact empty_subset _
  · simp

variable [SiteCore] [SiteData] [Cusp.Engine] [SiteAssets]
  [Ground.RegAPI] [Ha.PanelAPI] [HeaderFace] [Frame.InstantAPI] [Frame.ReadingAPI]
  [Hb.EndAPI] [Cusp.FlowAPI] [Cusp.CastAPI]
  {e : Env} {s : Site}

lemma clothe (hl : Legit e) (hg : SiteGood e false s)
    (hd : Cyl.IsCd (92 * e.θ.S / 100 : ℕ) s.g)
    {u v : Ground (Ten ℝ)}
    (hc : Ha.ChamberCopies 0.196 s.p (e.θ.palette + 10001) u v)
    (hm : Ha.Mantle 0.196 s.g u v)
    {west east : Ha.Setup} {ξ}
    (h : Ha.Fort e.θ west east ξ 0.196 u v e.θ.palette s.P)
    (hlaid : Laid e false s west east) (hp : 1 ≤ s.P) :
    ∃ t : Show e.θ, Outline e false t ∧
      t.site = s ∧ t.cap = 0.196 ∧ t.P = s.P ∧ t.u = u ∧ t.v = v := by
  have hv := hl.farm.turf
  have g := hg.posture.header
  let r := s.shell.rates e.θ.a
  -- Red frame on the physical representative.
  obtain ⟨F, ha, he⟩ := path_frame g (hd.of_le (Nat.cast_le.mpr (by upar at hv.tower)))
  have setup := h.hallI.setup
  obtain ⟨_, _, ht⟩ := setup.timed
  obtain ⟨c, hc0, hs⟩ := room hg.display ht.isClosed_locus setup.periodic hlaid.inside ha he
  -- Prepared cusp input over the west field.
  let i : Cusp.Input e.θ := (r, west.localS, u, fun t => (F t, 0))
  have ha' : Frame.Aligned s.P i.met r F := by
    refine aligned_transfer ha ?_ (fun t => ?_)
    · intro z
      change Reduced.decode (u.uncurry (z + tx s.P 0)) = Reduced.decode (u.uncurry z)
      simp [Ground.uncurry, sp_add, h.hallI.periodic _]
    · exact (tip_metric (f := s.shell) hm t
        (by rw [center g ha he]; exact src_tip g t)).symm
  have bright : Cusp.Bright e.θ r := by
    refine ⟨ha.valid, g.rates_s.trans ?_⟩
    have : (100 : ℝ) < e.θ.S := by exact_mod_cast show 100 < e.θ.S from by upar at hv.tower
    exact (one_div _).symm.trans_lt
      ((one_div_lt_one_div_of_lt (by norm_num) this).trans_eq (by norm_num))
  have tiny (t) := hs t 0 (by simpa using hc0.le)
  have inside (t) : sp (i.tip t) ∈ Ha.ki := by
    change rad (sp (tx t ((F t).X 0))) ≤ _
    rw [sp_tx]
    exact (tiny t).1.le.trans (by norm_num)
  have fine : i.Fine univ :=
    ⟨bright, fun t _ => (ha.good t).ok, fun t _ => h.hallI.good _ _ (inside t)⟩
  have damp := damp_tip i rfl h.armorI.damped fun t => ⟨inside t, (tiny t).2.1⟩
  have hi (j : ℕ) (hj : j ≤ e.θ.palette) : i.Class j univ :=
    ⟨profile_class setup.smooth.localS hj, profile_class h.hallI.profile hj⟩
  have hb := hi (Cusp.buffer e.θ) (by unfold Cusp.buffer Cusp.N; upar at hv.tower)
  have prep : i.Prepared s.P :=
    ⟨⟨⟨fine, hb⟩, fun _ _ => ha.facts.cd.contDiffAt.of_le (by decide),
      fun t _ => ha'.hasDerivAt t⟩, ha.pos,
      ⟨setup.periodic.localS, h.hallI.periodic, fun b => Prod.ext (ha.periodic b) rfl⟩,
      damp⟩
  obtain ⟨f, hf⟩ := (Cusp.CastAPI.cast hv prep).exists
  -- Put the cast slots into the apparatus.
  let t : Show e.θ :=
    { P := s.P, scene := west.shrink, damp := 0, k := 0, cut := c, rates := r,
      tape := 0, u := u, slots := fun b => (F b, f b), cap := 0.196, east := east,
      xi := ξ, v := v, site := s }
  have fine' : t.tip.Fine univ := { fine with }
  have q := Cusp.FlowAPI.regular hv (k := e.θ.xt / 20) fine'
    { hi _ (by unfold Turf.xt Cusp.depth Cusp.N; upar at hv.tower) with } hf.2
  rw [interior_univ] at q
  have safe (b) : ∀ x ∈ t.tip.footprint c b, Safe e s west b x := by
    rintro _ ⟨y, hy, rfl⟩
    exact hs b y (by simpa using hy)
  have li : t.Live e.θ.palette := by
    refine ⟨hv, hp, studio h.hallI, rfl,
      profile_class h.hallI.profile (by unfold Turf.xt; upar at hv.tower),
      hc.per_i, fits hc.canon_i (iso_of_le hc.iso_i (by omega)) hc.per_i,
      ⟨setup.periodic.localS, h.hallI.periodic, fun b => Prod.ext (ha.periodic b) (hf.1 b)⟩,
      ⟨⟨fine', hc0, fun b _ x hx => ?_⟩, { hb with }⟩,
      fun b hb => (q b hb).of_le (Nat.cast_le.mpr (Nat.le_succ _)), hf.2, damp, ?_,
      ha', ha'.facts.red⟩
    · simpa using (norm_le_rad x).trans_lt (safe b x hx).1
    · intro b _ x hx
      have hh := safe b x hx
      exact ⟨hh.1, hh.2.1, Or.inl (by change b ∉ tsupport (0 : He.Damp).pulse; simp)⟩
  have story : Story e false t :=
    ⟨hl, rfl, rfl, hg.posture, hd.of_le (Nat.cast_le.mpr (by
      unfold Turf.display Turf.xt; upar at hv.tower)), hm, he, rfl, ha⟩
  have hem : Hem e false t :=
    ⟨hlaid, ⟨c, rfl⟩, fun n hn b y hy => (hs b y hy).2.2 n hn⟩
  have union : t.Union e.θ.palette e.θ.palette :=
    ⟨h.cipher, h.hallE.studio, h.pair, hc.time_e, hc.canon_e,
      iso_of_le hc.iso_e (by omega), hc.per_e⟩
  refine ⟨t, ⟨story, li, iso_of_le hc.iso_i (by omega), ?_, union, ⟨h.armorI, h.armorE⟩,
    ⟨rfl, h.out_zero, hem, hg.marks⟩⟩, rfl, rfl, rfl, rfl, rfl⟩
  rw [Take.F, show t.k = 0 by rfl, He.Damp.op_off, add_zero]
  exact h.west_eq

theorem makePoseAPI [SiteBridge] [HeaderWorld] [SiteIntro] [Ha.PrepAPI] [Ha.CureAPI] :
    PoseAPI where
  pose {e s} hl hg hd := by
    have g := hg.posture.header
    have hv := hl.farm.turf.tower
    have hp := g.pole.long
    have hr : (0.196 : ℝ) ∈ Icc 0.193 0.202 := ⟨by norm_num, by norm_num⟩
    obtain ⟨u, v, hm, hc⟩ := Ha.CureAPI.make (m := e.θ.palette + 10001) hr g.p_pos
      (by upar at hv) g.base g.echo hd
    have pu := profile (j := e.θ.palette + 10000) hc.iso_i hc.per_i le_rfl
    have pv := profile (j := e.θ.palette + 10000) hc.iso_e hc.per_e le_rfl
    have hg' := hg.heart.reg
    have hj₂ : (2 : WithTop ℕ∞) ≤ (e.θ.palette + 10000 : ℕ) := by
      exact_mod_cast show 2 ≤ e.θ.palette + 10000 from by omega
    have vac := (Ha.CureAPI.vac_iff hr hm g.base
      (hd.of_le (by exact_mod_cast show 2 ≤ _ from by upar at hv))
      (pu.cd.of_le hj₂)
      (pv.cd.of_le hj₂)).mp hg'.vac
    obtain ⟨_, hw, hw'⟩ := SiteIntro.safe hg.posture
    obtain ⟨⟨west, east, ξ, h, hwest, he⟩,-⟩ := Ha.PrepAPI.prepare e.safety.rails e.θ.palette
      (by upar at hv) hg.heart hp (hw.valid g hw').rails pu pv hc.time_i hc.time_e hm vac
    obtain ⟨t, ho, ht, hcap, htp, hu, hv'⟩ := clothe hl hg hd hc hm h
      ⟨fun z hz => (hwest z hz).1, fun _ z hz => (hwest z hz).2, he⟩ hp
    refine ⟨t, ht, ho, ?_⟩
    rw [hcap, htp, hu, hv']
    have hj : (e.θ.S * 82 / 100) ≤ e.θ.palette + 10000 := by upar at hv
    refine Ha.CureAPI.cured hr (by rw [Render.coreLevel_eq, Render.baseLevel_eq]; upar at hv)
      (by upar at hv) (by upar at hv) hm g.base hg'
      (hd.of_le (Nat.cast_le.mpr (by upar at hv))) (g.ma.damped ?_)
      hc.time_i hc.time_e (pu.cd.of_le (by exact_mod_cast hj)) (pv.cd.of_le (by exact_mod_cast hj))
    exact (div_le_div_iff₀ (by exact_mod_cast show 0 < e.θ.S from by upar at hv)
      (by positivity)).mpr (by upar at hv)

end

/-! ## Strong moves -/

theorem makeGraftAPI [SiteCore] [SiteData] [KeyAPI] : GraftAPI where
  graft_self h := by
    simp only [Console.graft, Ha.plant_self, Shell.move_self, KeyAPI.playbill_self h]
    exact congrArg (Site.mk _ _) h.east.update
  mute h he := by
    have s := h.studio.setup
    obtain ⟨_, _, ht⟩ := s.timed
    exact ((s.periodic.expand h.studio.valid).output_valid ht.expand h.period).eq_of_cell
      ⟨fun _ => rfl, fun _ _ _ => rfl⟩ s.periodic (fun n i => he (n, i))

open Branching.Cyl SmoothBranching.Cyl Branching.EAlg SmoothBranching.EAlg

lemma iso_drift {j : ℕ} {u : Ground (Ten ℝ)} {v : Hy (Ground (Ten ℝ))}
    (hu : ContDiff ℝ j u.uncurry) (hv : v - u ≺₀g[Ground.Iso (j + 1) univ] 1) :
    Ev (ContDiff ℝ j v.uncurry) ∧ TendsCOn j uf (fun _ => v.uncurry) u.uncurry univ := by
  obtain ⟨r, hb, hs⟩ := hv
  have hc : Ev (ContDiff ℝ j v.uncurry) := by
    refine hb.mono fun hv => ?_
    rw [← sub_add_cancel v u]
    exact (contDiff_iff_contDiffAt.mpr fun z =>
      (Ground.Iso_class hv isOpen_univ).at (mem_univ _)).add hu
  refine ⟨hc, fun x _ => TendsCAt.of_tendsto_jnorm_sub hu.contDiffAt
    ((tendsto_fst.eventually hc).mono fun _ h => h.contDiffAt) ?_⟩
  have hr : Tendsto @r uf (𝓝 0) := near_zero_iff.mpr (little_one_iff.mp (Budget.little_base.mp hs))
  exact squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..)
    ((tendsto_fst.eventually hb).mono fun _ h => Ground.Iso_jnorm h isOpen_univ (mem_univ _))
    (hr.comp tendsto_fst)

lemma strong_via_move {φ : Farm} {s : Shell} {t : Hy Shell}
    (hs : Coated φ s) (hm : Ev (s.move t.g = t))
    (he : Ev (Echo s.p t.g)) (hc : Ev (IsCd φ.j t.g))
    (ht : TendsCOn φ.j uf (fun _ => t.g) s.g X) :
    StrongShell φ uf (@t) s := by
  have d := hs.strong_move he hc ht
  exact ⟨(hm.and d.same).mono fun ⟨h, hs⟩ => (congrArg _ h).symm.trans hs,
    (hm.and d.coated).mono fun ⟨h, hc⟩ => h ▸ hc, ht,
    fun x hx => (d.tends_f x hx).congr ((tendsto_fst.eventually hm).mono fun _ h =>
      congrFun (congrArg Shell.f h) _) (by rfl)⟩

section
open SmoothBranching.Extensions

variable [SiteCore] [SiteData] [Cusp.Engine] {e : Env} {laser : Bool} {s : Console e.θ}
  {t : Hy (Console e.θ)}

lemma dirt (h : Motion e laser s t) : Ev (t.site.shell.dirty = s.site.shell.dirty) :=
  h.graft.mono fun he => by rw [he]; exact Shell.move_dirty ..

lemma drift [SiteContinuation] [TipAPI] [Frame.ReadingAPI]
    (h : Motion e laser s t) : KeyDrift e laser s t := by
  have o := h.palette.outline
  have hv := o.live.valid.tower
  have hj : e.θ.display + 1 ≤ e.θ.palette := by unfold Turf.display Turf.xt; upar at hv
  have hj' : e.θ.display + 1 ≤ 3 * e.θ.display := by unfold Turf.display Turf.xt; upar at hv
  have hj'' : e.farm.j ≤ e.θ.display := by unfold Turf.display Turf.xt; upar at hv
  have hfin : (e.θ.display : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have cu := (profile o.iso o.live.per hj).cd
  have cv := (profile o.union.iso o.union.per hj).cd
  obtain ⟨du, tu⟩ := iso_drift cu (h.u.iso_of_le hj')
  obtain ⟨dv, tv⟩ := iso_drift cv (h.v.iso_of_le hj')
  have he : Ev (Ha.plant s.site.g s.u s.v t.u t.v = t.site.g) :=
    h.graft.mono fun he => by rw [he]; rfl
  -- Strong convergence applies to the representative itself,
  -- not only to the chamber metrics determined by it.
  have hc : Ev (IsCd e.θ.display t.site.g) :=
    (he.and (du.and dv)).mono fun ⟨he, du, dv⟩ => by
      rw [← he]; exact Ha.isCd_plant hfin o.story.display cu cv du dv
  have ht : TendsCOn e.θ.display uf (fun _ => t.site.g) s.site.g X := by
    have t' := Ha.tendsCOn_plant hfin (fun x hx => (o.story.display.contDiffAt hx).tendsCAt)
      (fun _ _ => cu.contDiffAt.tendsCAt) (fun _ _ => cv.contDiffAt.tendsCAt) tu tv
    rw [Ha.plant_self] at t'
    exact fun x hx => (t' x hx).congr
      ((tendsto_fst.eventually he).mono fun _ h => congrFun h _) (by rfl)
  have hk := o.story.posture.header.coated
  have hs : StrongShell e.farm uf (fun _ => t.site.shell) s.site.shell := by
    refine strong_via_move hk (h.graft.mono fun he => by rw [he]; rfl) ?_
      (hc.mono fun hc => hc.of_le (by exact_mod_cast hj''))
      (fun x hx => (ht x hx).of_le (by exact_mod_cast hj''))
    refine (he.and (h.period.and (h.play.and h.union))).mono fun ⟨he, hp, hq, hu⟩ => ?_
    change Echo _ t.site.g
    rw [← he]
    have p : s.P = Cyl.shift s.site.shell.p := o.story.period
    exact Ha.echo_plant hk.echo (p ▸ o.live.period) (p ▸ o.union.period)
      (hp.trans p ▸ hq.period) (hp.trans p ▸ hu.period)
  have hd := (dirt h).mono fun he => subset_of_eq he
  refine ⟨o.story, o.cues.marks, h.palette.keyed, ?_, h.play.mono fun q => q.aligned.periodic_g,
    hs, ht, hd, h.job, h.kit, h.device, h.inactive, h.knobs, h.slip,
    h.graft.mono (fun he => by rw [he]; rfl),
    h.graft.mono (fun he => by rw [he]; rfl),
    h.graft.mono (fun he => by rw [he]; rfl)⟩
  have post : Ev (Posture e laser t.site.shell) :=
    SiteContinuation.posture_strong o.story.posture hs hd
  have hp : Ev (t.P = t.site.P) :=
    (h.period.and hs.same_P).mono fun ⟨hp, he⟩ => hp.trans (o.story.period.trans he.symm)
  have hm : Ev (Ha.Mantle t.cap t.site.g t.u t.v) :=
    (he.and (h.cap.and h.union)).mono fun ⟨he, hc, hu⟩ => by
      rw [hc, ← he]
      exact o.story.mantle.plant_mantle
        (by rw [o.story.cap]; exact ⟨by norm_num, by norm_num⟩) hu.pairing.cuff
  exact ((h.cap.and hp).and ((post.and hc).and (hm.and (h.play.and
    (tips o.story h.slots))))).mono fun ⟨⟨ha, hp⟩, ⟨post, hc⟩, hm, hq, ht⟩ =>
    TipAPI.make o.story.legit (ha.trans o.story.cap) hp post hc hm hq.aligned ht

lemma shields [Ha.LeaseAPI] [Ha.Extension.Stability]
    (h : Motion e laser s t) : Ev t.Shielded := by
  have o := h.palette.outline
  have hv := o.live.valid
  have hj : 1000000 ≤ 3 * e.θ.display := by unfold Turf.display Turf.xt; upar at hv.tower
  have hj' : 1000000 + 1 ≤ e.θ.palette := by upar at hv.tower
  have hj'' := (Nat.le_succ _).trans hj'
  obtain ⟨_, i, r⟩ := halls o.live o.iso o.union (Nat.cast_le.mpr hj'') hj' hj'
  have hp : Ev (Ha.HallI t.setup t.u 1000000 s.P ∧ Ha.HallE t.east t.xi s.cap t.v 1000000 s.P) :=
    (h.period.and (h.cap.and (h.play.and h.union))).mono fun ⟨hp, hc, hp', hu⟩ => by
      rw [← hp, ← hc]
      exact (halls (j := 1000000) hp'.toLive hp'.sound hu le_top
        (by unfold Turf.sound; upar at hv.tower)
        (by unfold Turf.pitch Turf.sound Turf.cash; upar at hv.tower)).2
  have w := Ha.LeaseAPI.persistI o.shielded.west i hv (hp.mono And.left)
    (h.u.iso_of_le hj) (h.west.of_le hj)
  -- East: renew extension guard, then armor.
  have seed : Ha.Extension.Safe e.θ s.cap s.P 1000000 s.east s.xi s.v :=
    ⟨r.studio, o.shielded.east.guard, iso_of_le o.union.iso hj'', o.union.per, r.periodic⟩
  have v := h.v.iso_of_le hj
  have a := h.east.of_le hj
  have near := Ha.Extension.Stability.near_aux ⟨by decide, by upar at hv.tower⟩ seed a.keys
    (hp.mono fun hp => hp.2.studio.setup) (hp.mono fun hp => hp.2.studio.valid)
    (h.union.mono fun u => u.per) (hp.mono fun hp => hp.2.periodic) a.wires h.xi v
  have east := Ha.LeaseAPI.persistE o.shielded.east r hv (hp.mono And.right) v a h.xi
    (near.mono fun h => h.guard)
  exact ((w.and east).and (h.period.and h.cap)).mono fun ⟨⟨w, e⟩, hp, hc⟩ =>
    ⟨by rwa [hp], by rwa [hp, hc]⟩

variable [Tracks] [Ha.LeaseAPI] [Ha.Extension.Stability]
  [SiteContinuation] [SiteAssets]
  [HeaderFace] [HeaderWeak] [Hb.EndAPI]
  [KeyAPI] [GraftAPI] [TipAPI] [Frame.ReadingAPI] [SightAPI]

lemma land (h : Motion e laser s t) : Landing e laser s t := by
  have d := drift h
  obtain ⟨hp, hr⟩ := KeyAPI.drift d
  have sites (hm : Ev (SiteMarks e t.site)) : StrongSite e uf (fun _ => t.site) s.site := by
    refine ⟨d.shells, d.dirty, hp, fun x hx => (d.high x hx).of_le ?_, hm.mono fun h => h.marked⟩
    rw [d.story₀.legit.job_loss]
    exact_mod_cast show _ ≤ e.θ.display by
      unfold Turf.display Turf.xt; upar at d.story₀.legit.farm.turf.tower
  have duet : Ev (Duet e laser t.toShow) :=
    ((d.story.and h.play).and (h.union.and (shields h))).mono
      fun ⟨⟨hs, hq⟩, hu, hk⟩ => ⟨hs, hq, hu, hk⟩
  have deck (hc : Ev t.Cold) (hw : Ev (∀ r ∈ t.cmd.job.rows, t.outputs (.row r) = 0))
      (ha : Ev (∀ i ∈ t.east.cells t.P, t.outputs (.alloc i) = 0)) :
      Ev (Decking e laser t.toShow) := by
    have hm : Ev (SiteMarks e t.site) :=
      ((hr.and hc).and (hw.and h.detune)).mono fun ⟨⟨hr, hc⟩, hw, hd⟩ =>
        hr.west hc.2.1 hc.2.2 hd hw
    have hem := motion_hem h (sites hm) d.story hm
    exact ((hc.and ha).and (duet.and (hm.and hem))).mono fun ⟨⟨hc, ha⟩, duet, hm, hem⟩ =>
      ⟨duet, hc.1, duet.union.mute ha, hem, hm⟩
  refine ⟨d.shells, d.high, dirt h, hp, duet, hr.mono (fun h => h.stereo), deck, ?_, ?_⟩
  · intro hc he
    have hw : Ev (∀ r ∈ t.cmd.job.rows, t.outputs (.row r) = 0) :=
      he.mono fun he r hr => he ⟨_, (row_mem_board ..).mpr hr⟩
    refine (deck hc hw (he.mono fun he i hi => he ⟨_, (alloc_mem_board ..).mpr hi⟩)).and ?_
    exact ((hr.and hc).and (he.and h.detune)).mono fun ⟨⟨hr, hc⟩, he, hd⟩ =>
      (hr.full hc.2.1 hc.2.2 hd
        (fun r hr => he ⟨_, (row_mem_board ..).mpr hr⟩)
        (fun i hi => he ⟨_, (pin_mem_board ..).mpr hi⟩)).1
  · intro hl
    have hg := SiteContinuation.strong h.good (sites (hl.mono fun h => h.deck.cues.marks))
    exact (hl.and (hg (hl.mono fun h => SightAPI.gain h))).mono fun ⟨hl, hg⟩ => ⟨hl, hg⟩

theorem makeMoveAPI : MoveAPI where
  land := land

end

/-! ## Returning from a move

For cold plays the stronger continuity guarantees let us invoke
uniform renewal estimates. The seam limit obtained this way is used
twice: for stability, and to re-latch if outputs vanish.
-/

lemma dial_near {ι : Type} {x : ι → ℝ} {y : Hy (ι → ℝ)} (h : y - x ≺₀g[dialGauge] 1)
    (i : ι) : Near (𝓝 (x i)) (y i) :=
  slight (.const _) (Budget.little_base.mp
    (gbound_ofNorm_iff.mp (h.map (.of_forall fun _ h => h.2 i))))

section

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [PaletteAPI]
  {e : Env} {laser : Bool} {s : Console e.θ} {t : Hy (Console e.θ)}

lemma motion (h : Fitted e laser s) (c : s.Close t) (a : Ev t.OnAir)
    (g : Ev (t.site = s.graft t.toRun t.cmd)) : Motion e laser s t := by
  have hv := h.latch.deck.duet.play.valid
  have hj : 3 * e.θ.display ≤ 2 * e.θ.S := by unfold Turf.display Turf.xt; upar at hv.tower
  refine ⟨h.latch.palette, h.good, g, c.near.period, c.cap, c.near.cut,
    a.mono (·.on), a.mono (·.union), c.near.setup.of_le hj, c.east.of_le hj, c.xi,
    ?_, c.v.iso_of_le
      (by unfold Turf.display Turf.xt Turf.pitch Turf.sound Turf.cash; upar at hv.tower),
    ?_, c.job, c.kit, c.device, a.mono (·.off), fun i _ => dial_near c.knobs i,
    fun i _ => ⟨dial_near c.slip i, a.mono (·.nonneg i)⟩, a.mono (·.zero)⟩
  · exact c.near.image.map (.of_forall fun _ h => Ground.Iso_of_le h.1
      (by unfold Turf.display Turf.xt; upar at hv.tower))
  · intro b
    refine Budget.little_base.mp (gbound_ofNorm_iff.mp
      (c.near.image.map (.of_forall fun _ h => ?_)))
    exact (norm_fst_le _).trans (Gauge.cube_apply h.2.1 (mem_univ b))

variable [Gear.Climate] [PaletteGearAPI] [FamiliarAPI] [LoaderAPI] [PhiAPI] [Take.Loom]
  [StateAPI] [Green.Cold] [Green.Dichotomy] [OcclusionAPI] [MoveAPI]

lemma back (h : Fitted e laser s) (c : s.Close t) (a : Ev t.OnAir)
    (g : Ev (t.site = s.graft t.toRun t.cmd)) (hc : Ev t.Cold) :
    Return e laser s t := by
  have m := motion h c a g
  have l := m.land
  have p := h.latch.deck.duet.play
  have w := h.latch.palette.mellow
  have rack : Ev (t.cmd.rack = s.cmd.rack) :=
    (m.job.and m.kit).mono fun ⟨hj, hk⟩ => by rw [Cmd.rack, hj, hk]; rfl
  have admit : Ev (s.cmd.rack.Admit e.θ t.P t.k t.I) :=
    (rack.and a).mono fun ⟨hr, a⟩ => hr ▸ a.admit
  have d : s.Home t.toTake :=
    ⟨c.near.familiar p.valid, p.toLive.of_le le_top,
      m.play.mono fun p => p.toLive.of_le le_top⟩
  obtain ⟨_, _, load⟩ := w.exists_loaded d.ref
  have test := load.check d admit (Or.inl (hc.mono And.left))
  have lim := Take.Loom.limit p ⟨_, load.base⟩ c.near (m.play.mono (·.toBasic)) test
  refine ⟨l, ?_, (test.and m.play).mono fun ⟨ht, p⟩ => PhiAPI.golden ⟨_, ht⟩ p,
    lim, lim.stable, ?_, ?_⟩
  · exact (test.and m.play).mono fun ⟨ht, p⟩ => Take.Loom.ready p ⟨_, ht⟩
  · have mell : Ev (t.Mellow s.cmd.rack) := by
      refine d.mellow_actual w (m.u.iso_of_le ?_) (m.slots 0) (hc.mono And.left) ?_
      · unfold Turf.display Turf.xt; upar at p.valid.tower
      refine (hc.and admit).mono fun ⟨hc, D, _, _, hd, h⟩ n hn => ?_
      simpa [hd hc.1] using h n hn
    exact (rack.and (m.play.and mell)).mono fun ⟨r, p, mell⟩ => ⟨p, by rwa [r]⟩
  · intro he
    have deck := l.deck hc he
    have hp := OcclusionAPI.persists h.latch c lim a (deck.mono And.left) (deck.mono And.right)
    exact l.fit ((deck.and hp).mono fun ⟨⟨d, k⟩, p⟩ => ⟨d, k, p⟩)

theorem makeBackAPI : BackAPI where
  back := back

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.DressingRoom.makeStage
  Stabilization.Branching.Stab.DressingRoom.makeLatchAPI
  Stabilization.Branching.Stab.DressingRoom.makePaletteGearAPI
  Stabilization.Branching.Stab.DressingRoom.makePaletteAPI
  Stabilization.Branching.Stab.DressingRoom.makeStoryAPI
  Stabilization.Branching.Stab.DressingRoom.makePoseAPI
  Stabilization.Branching.Stab.DressingRoom.makeGraftAPI
  Stabilization.Branching.Stab.DressingRoom.makeMoveAPI
  Stabilization.Branching.Stab.DressingRoom.makeBackAPI
  Stabilization.Branching.Stab.DressingRoom.makeHemAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DressingRoom
