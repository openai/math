module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Setup
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Routes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondLineupAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondMountAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# Geometry for two-probe jobs

`trip_prepares` gives the geometry for constructing both probes as
single-probe jobs. See `Beat.Setup` for the specifications. This is
a localization argument for V J2; main point, after lengthening the
echo period, suitably narrow beams can meet

* the listening arc only near the event;
* one another, counting echoes, only with no relative echo delay,
  phases transverse, in an inner time slab or its repeats, and
  away from the vertices in the sense of punctured beam patches.

Internally the progression is:

* `Base`: trip;
* `Calm`: after lengthening the period (isolate encounters by Sync);
* `Wired`: both probe jobs installed (Venue gives the beam API);
* `Pair`: narrow beam widths to prepare the interaction region;
* `Good`: all the geometry. Still able to choose smaller apertures,
  to concentrate waves near the event via `Focused`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter

-- begin internal

namespace Prepare

open Topology Set ER Ray Veil Focus Kernel Wedge Station

variable {c : Source.Config} {s : Station c}
  {r : Trip} {R : ℝ} {m : Mode} {i : Bool} {t : ℝ}
  {z w : Z} {x : Pt}

/-! ## Large tiling isolates echo interactions

`Sync` means the two launches can meet only synchronously
(with a lower time cutoff T on the first launch in adjoint mode).
If both past tails are good we also put meetings into the
inner slab `|t| < L/3`. These apply even to small bundles.
-/

def spot (z : Z) : Spot := (z.time, z.phase)

def Sync (s : Station c) (m : Mode) (T : ℝ) (z w : Z) : Prop :=
  ∀ (x : Pt) (n : ℤ), s.Reaches (spot z) x → s.Reaches (spot w) (s.step n x) →
    (m = .adjoint → T ≤ x 0) →
    n = 0 ∧ (m = .forward → |x 0| < s.L / 3)

def SyncNear (s : Station c) (m : Mode) (T : ℝ) (z w : Z) : Prop :=
  ∀ᶠ p in 𝓝 (z, w), Sync s m T p.1 p.2

lemma step_zero (s : Station c) (x : Pt) : s.step 0 x = x := by
  simp [step]

lemma large_period (hs : s.Good) (t : ℝ) :
    ∀ᶠ n in atTop, t < (s.tile n).L / 3 := by
  change ∀ᶠ n : ℕ in atTop, t < n * s.L / 3
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (t * 3 / s.L))]
    with n hn
  exact (lt_div_iff₀ (by norm_num)).mpr ((div_lt_iff₀ hs.pos).mp hn)

lemma sync_tile [c.Ready] (hs : s.Good)
    (hz : s.InView (spot z)) (hw : s.InView (spot w))
    (fz : m = .forward → Fair s z) (fw : Fair s w)
    (hne : z.label s ≠ w.label s) (T : ℝ) :
    ∀ᶠ n in atTop, SyncNear (s.tile n) m T z w := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ᶠ p in 𝓝 (spot z, spot w),
      ∀ x, s.Reaches p.1 x → s.Reaches p.2 x → m = .forward → |x 0| ≤ t := by
    cases m
    · obtain ⟨t, ht⟩ := hz.bounded_time hw hs (fz rfl) fw
        (hs.records_ne hz hw (fz rfl) fw hne)
      exact ⟨t, ht.mono (fun _ h x a b _ => h x a b)⟩
    · exact ⟨0, Eventually.of_forall fun _ _ _ _ e => nomatch e⟩
  filter_upwards [hz.zero_delay hw hs T, large_period hs t] with n hN hl
  have h : Continuous spot :=
    continuous_iff_continuousAt.mpr fun _ => Z.cont_time.prodMk Z.cont_phase
  have hp : Tendsto (fun p : Z × Z => (spot p.1, spot p.2))
      (𝓝 (z, w)) (𝓝 (spot z, spot w)) :=
    ((h.comp continuous_fst).prodMk (h.comp continuous_snd)).continuousAt
  filter_upwards [hp.eventually hN, hp.eventually ht] with p hN ht
  intro x k a b e
  have hk := hN _ x a b
    (fun bad => e (by cases m; exact (fz rfl bad).elim; rfl))
    (fun bad => (fw bad).elim)
  rw [hk, step_zero] at b
  exact ⟨hk, fun f => lt_of_le_of_lt (ht x a b f) hl⟩

structure Base (s : Station c) (R : ℝ) (m : Mode) (r : Trip) : Prop where
  good : s.Good
  lobby : s.Lobby R
  valid : r.Valid s R m

structure Calm (s : Station c) (R : ℝ) (m : Mode) (r : Trip) : Prop
    extends Base s R m r where
  pair : SyncNear s .forward r.T (r.vertex s false) (r.vertex s true)
  arc (i : Bool) : SyncNear s m r.T (r.listen s r.T) (r.vertex s i)
  time : |r.time| < s.L / 3
  lineup (i : Bool) : s.Lineup (fun _ : Fin 1 => r.p i)

namespace Base
variable [c.Ready] (h : Base s R m r)
include h

lemma launch (i : Bool) : Launch R (r.vertex s i) :=
  ((h.valid.probes i).start h.good h.lobby).toLaunch

lemma view (i : Bool) : s.InView (spot (r.vertex s i)) :=
  ((h.valid.probes i).start h.good h.lobby).view h.good h.lobby

lemma label (i : Bool) : (r.vertex s i).label s = s.past (r.p i) := by
  have p := h.launch i
  have e : (r.vertex s i).sky s.glass = r.p i := Z.sky_ofPort (p.temporal h.good h.lobby)
  rw [p.label_sky h.good h.lobby, e]

lemma fair (i : Bool) : Fair s (r.vertex s i) := by
  rw [Fair, h.label]
  exact (h.valid.probes i).inlet.past

lemma distinct : (r.vertex s false).label s ≠ (r.vertex s true).label s := by
  rw [h.label, h.label]
  exact h.valid.distinct

lemma apart (i : Bool) : (r.vertex s i).label s ≠ (r.listen s r.T).label s := by
  rw [h.label, (h.valid.start h.good h.lobby).toLaunch.label_sky h.good h.lobby]
  exact (h.valid.probes i).apart

lemma calm_tile : ∀ᶠ n in atTop, Calm (s.tile n) R m r := by
  have hp := sync_tile (m := .forward) h.good (h.view false) (h.view true)
    (fun _ => h.fair _) (h.fair _) h.distinct r.T
  have ha : ∀ᶠ n in atTop, ∀ i, SyncNear (s.tile n) m r.T (r.listen s r.T) (r.vertex s i) := by
    have l := h.valid.start h.good h.lobby
    exact eventually_all.mpr fun i => sync_tile h.good (l.view h.good h.lobby) (h.view i)
      l.fair (h.fair i) (h.apart i).symm r.T
  have hu : ∀ᶠ n in atTop, ∀ i, (s.tile n).Lineup (fun _ : Fin 1 => r.p i) := by
    apply eventually_all.mpr
    intro i
    have p := h.valid.probes i
    exact (h.lobby.sight h.good p.inlet p.shell p.miss).tile_one h.good
  filter_upwards [hp, ha, hu, eventually_gt_atTop 0, large_period h.good |r.time|]
    with n hp ha hu hn ht
  exact ⟨⟨h.good.tile hn, h.lobby.tile h.good hn, h.valid.tile h.good hn⟩, hp, ha, ht, hu⟩

end Base

/-! ## Install one prepared job per probe

Both jobs have the same deck, box, and width. We have a fixed width
and the jobs can still be narrowed as needed. From now on `a`
has the fixed width. -/

variable {a : Setup s}

def resize (a : Setup s) (w : ℝ) : Setup s := {a with w := w}

def ready (a : Setup s) : Prop := ∀ i : Bool, ∃ v : (a.job i).Venue, v.Prepared

structure Wired (R : ℝ) (m : Mode) (r : Trip) (a : Setup s) : Prop
    extends Calm s R m r where
  deck : s.Deck a.D
  ready : ready a
  cover : tsupport s.profile ⊆ a.box
  nominal (i : Bool) : Port.onAxis (a.beam i).a (a.beam i).o = r.p i
  route : r.Itinerary s (interior a.D.wedge) R m a.F
  narrow : ∀ᶠ w in 𝓝[>] 0, Prepare.ready (resize a w)

lemma Calm.box [c.Ready] (h : Calm s R m r) (B : Set (X 3)) (hc : IsCompact B)
    (ho : ∀ x ∈ B, X.tail x ≠ 0) :
    ∃ C, IsCompact C ∧ (∀ x ∈ C, X.tail x ≠ 0) ∧ B ⊆ C ∧ tsupport s.profile ⊆ C ∧
      ∀ i, s.record (r.p i) ∈ interior C := by
  obtain ⟨_, hk, he, hsub, hf⟩ := (h.lineup false).exists_box h.good _
    (hc.union h.good.profile.compact) (by
      rintro x (g | g)
      · exact ho x g
      · exact h.good.profile.offAxis x g)
  obtain ⟨C, k, e, sub, ht⟩ := (h.lineup true).exists_box h.good _ hk he
  have g := hsub.trans (interior_subset.trans (sub.trans interior_subset))
  refine ⟨C, k, e, subset_union_left.trans g, subset_union_right.trans g, ?_⟩
  rintro (_ | _)
  · exact sub (interior_subset (hf 0))
  · exact ht 0

lemma mount_beam [c.Ready] (hs : s.Good) {p : Port} {C : Set (X 3)} {F : Forge}
    (hp : s.Lineup (fun _ : Fin 1 => p)) (hc : s.Home F C) (hi : s.record p ∈ interior C)
    (hu : F.upper ∈ Ico F.upper (2 * F.upper)) :
    ∀ᶠ δ in 𝓝[>] 0, ∃ b : Beam, Port.onAxis b.a b.o = p ∧ ∀ᶠ w in 𝓝[>] 0,
      ∃ v : (Job.mk s (F.drum F.upper δ) C 1 1 (fun _ => b) w).Venue, v.Prepared := by
  filter_upwards [hp.mount hs hc (fun _ => hi) hu one_pos] with δ hd
  obtain ⟨T, a, ha, h⟩ := hd.exists
  refine ⟨a.beam 0, ha.nominal 0, ?_⟩
  filter_upwards [h] with w hw
  rw [show (fun _ : Fin 1 => a.beam 0) = a.beam from funext fun i => by rw [Subsingleton.elim i 0]]
  exact ⟨_, (hw 1).1⟩

lemma Calm.wire [c.Ready] (h : Calm s R m r) (B : Set (X 3)) (hc : IsCompact B)
    (ho : ∀ x ∈ B, X.tail x ≠ 0) :
    ∃ a : Setup s, Wired R m r a ∧ B ⊆ a.box := by
  obtain ⟨C, hc, ho, hB, hcover, hi⟩ := h.box B hc ho
  obtain ⟨F, hF⟩ := h.good.exists_home hc ho
  have hu : F.upper ∈ Ico F.upper (2 * F.upper) := ⟨le_rfl, by linarith only [hF.engine.upper]⟩
  have hm : ∀ᶠ δ in 𝓝[>] 0, ∀ i : Bool, ∃ b : Beam, Port.onAxis b.a b.o = r.p i ∧ ∀ᶠ w in 𝓝[>] 0,
      ∃ v : (Job.mk s (F.drum F.upper δ) C 1 1 (fun _ => b) w).Venue, v.Prepared :=
    eventually_all.mpr fun i => mount_beam h.good (h.lineup i) hF (hi i) hu
  obtain ⟨δ, hm, hd⟩ := (hm.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hF.engine.top))).exists
  have deck := hF.deck h.good hu hd
  choose beam hnom hn using hm
  obtain ⟨A, ha⟩ := h.valid.itinerary h.good h.lobby (covers_deck deck)
  let a (w) : Setup s := ⟨F.drum F.upper δ, C, w, beam, A⟩
  have hp : ∀ᶠ w in 𝓝[>] 0, ready (a w) := eventually_all.mpr hn
  obtain ⟨w, hw⟩ := hp.exists
  exact ⟨a w, ⟨h, deck, hw, hcover, hnom, ha, hp⟩, hB⟩

namespace Wired
variable (h : Wired R m r a)
include h

lemma smaller : ∀ᶠ w in 𝓝[>] 0, Wired R m r (resize a w) :=
  h.narrow.mono fun _ hw => ⟨h.toCalm, h.deck, hw, h.cover, h.nominal, h.route, h.narrow⟩

lemma wpos : 0 < a.w := (h.ready false).choose_spec.pos

lemma testable (i : Bool) : (a.job i).Testable :=
  ⟨rfl, rfl, ⟨_, (h.ready i).choose_spec.toSound⟩, h.deck, h.cover⟩

lemma slack : a.w ≤ 32 * a.w := by linarith only [h.wpos]

lemma beam (i : Bool) : (a.beam i).Good s.glass a.arena a.w :=
  ((h.ready i).choose_spec.beam (a.index i)).mono h.slack

lemma labels (i : Bool) : (a.beam i).o ∈ Labels (a.beam i).o a.w :=
  (h.beam i).center.center h.wpos.le

lemma seed_eq (i : Bool) : Z.seed s.glass (a.beam i).a (a.beam i).o = r.vertex s i := by
  rw [Z.seed, h.nominal]
  rfl

lemma seed_lim (i : Bool) : Tendsto (Z.seed s.glass (a.beam i).a)
    (𝓝 (a.beam i).o) (𝓝 (r.vertex s i)) := by
  rw [← h.seed_eq]
  exact (Z.seed_reg ((h.beam i).launch (h.labels i))).continuousAt

lemma fire_eq (i : Bool) :
    (a.beam i).a.fire s.glass (a.beam i).o t = (r.probe s i t).1 := by
  rw [← Z.fire_seed, h.seed_eq]
  rfl

lemma fire_event (i : Bool) :
    (a.beam i).a.fire s.glass (a.beam i).o r.time = r.event := by
  rw [h.fire_eq, (h.valid.probes i).meets]

lemma clock (i : Bool) : (a.beam i).o 0 = (r.p i).time := by
  rw [← h.nominal]
  rfl

variable [c.Ready]

lemma can (hx : x ∈ Labels (a.beam i).o a.w) (ht : t ≤ (a.beam i).hi) :
    (Z.seed s.glass (a.beam i).a x).can s.glass s.clear t := by
  have g := (h.ready i).choose_spec.segment (i := a.index i) h.deck
    (labels_mono h.slack hx) ht
  change Segment _ _ _ (Sky.phase _ _ (ang (X.tail x))) _ at g
  rw [ang_of_mem hx.1] at g
  exact g

lemma point_hi (i : Bool) : r.time < (a.beam i).hi := by
  have g := (h.ready i).choose_spec.reach_hi h.deck (a.index i)
  change s.reach (Port.onAxis (a.beam i).a (a.beam i).o) < _ at g
  rw [h.nominal, reach, ← (h.valid.probes i).aim] at g
  have f := (h.launch i).flying h.good h.lobby
  have j := (h.route.probe i r.time left_mem_uIcc).joins.subset
    (inter_subset_right.trans clear_tube)
  have l := (f.le h.good j).mp (by rw [(h.valid.probes i).meets]; exact h.valid.point)
  rw [Trip.time_probe] at l
  exact lt_of_le_of_lt l g

lemma times_ok (i : Bool) (ht : t ∈ uIcc r.time r.T) :
    t < (a.beam i).hi ∧ t ≠ (a.beam i).o 0 := by
  have v := (h.beam i).lt_hi (h.labels i)
  rw [h.clock] at v ⊢
  cases m
  · rw [uIcc_of_le (le_of_lt h.valid.pass.1)] at ht
    have e := lt_of_le_of_lt ht.2 (h.valid.probes i).time
    exact ⟨e.trans v, e.ne⟩
  · rw [uIcc_of_ge (le_of_lt h.valid.pass.1)] at ht
    exact ⟨lt_of_le_of_lt ht.2 (h.point_hi i),
      (lt_of_lt_of_le (h.valid.probes i).time ht.1).ne'⟩

lemma matched : r.Matched s a.phase := fun i =>
  ⟨_, _, _, h.wpos, h.beam i, h.nominal i, h.point_hi i, (h.times_ok i right_mem_uIcc).1, rfl⟩

lemma grad (i : Bool) : grad4 (a.phase i) r.event = r.k s i := by
  have ok := h.times_ok i left_mem_uIcc
  have g := (h.beam i).decodes _ (h.labels i) _ ok.1.le ok.2
  rw [← h.fire_event i, Setup.phase, beam_grad g, h.seed_eq, (h.valid.probes i).k]
  rfl

lemma probe_punct (i : Bool) (ht : t ∈ uIcc r.time r.T) :
    (r.probe s i t).1 ∈ a.punct i 0 := by
  rw [← h.fire_eq]
  have ok := h.times_ok i ht
  exact Beam.fire_punct ((h.beam i).center.center le_rfl) ok.1.le ok.2

lemma event_punct (i : Bool) : r.event ∈ a.punct i 0 :=
  (h.valid.probes i).meets ▸ h.probe_punct i left_mem_uIcc

omit [c.Ready] in section

lemma mem (hx : x ∈ interior a.D.wedge ∩ s.clear) : x ∈ interior a.arena := by
  refine interior_maximal ?_
    (isOpen_interior.inter open_clear) hx
  intro y hy
  refine ⟨interior_subset hy.1, ?_⟩
  change X.tail y ≠ a.D.o
  rw [h.deck.nest.sturdy.choose_spec.center]
  exact (interior_subset hy.2).2.1

lemma heard (hl : Trip.Leg s (interior a.D.wedge) R m z w) : a.Heard R m w :=
  ⟨h.mem hl.joins.symm.start, by rintro rfl; exact hl.band, hl.away⟩

end

end Wired

/-! ## Beam incidence

We work with actual rays of a beam: `seed` at launch, `aim` later (or earlier).
Beam membership implies a `Strike` after shifting time by some echo period.
Three facts: meetings on one side of launch are unique for rays of different
past labels; strike pairs are oblique for different past labels (away from vertex
times); strike is closed as the label tends to nominal (`strike_lim`).
-/

variable {j : Bool} {p q : Pt} {v : ℝ}

def seed (a : Setup s) (i : Bool) := Z.seed s.glass (a.beam i).a

def aim (a : Setup s) (i : Bool) (p : Pt) (t : ℝ) :=
  (seed a i p).atTime s.glass t

structure Strike (a : Setup s) (i : Bool) (p x : Pt) : Prop where
  label : p ∈ Labels (a.beam i).o a.w
  time : x 0 ≤ (a.beam i).hi
  loc : (aim a i p (x 0)).1 = x

lemma echo (hv : v ≤ a.w) (hx : x ∈ a.tubes i v) :
    ∃ n : ℤ, ∃ p ∈ Labels (a.beam i).o v, Strike a i p (s.step n x) := by
  obtain ⟨_, n, ht, p, hp, e⟩ := hx
  exact ⟨-n, p, hp, labels_mono hv hp, ht, e⟩

namespace Wired
variable [c.Ready] (h : Wired R m r a)
include h

lemma reaches (hp : Strike a i p x) : s.Reaches (spot (seed a i p)) x :=
  ⟨((h.can hp.label hp.time).subset clear_tube).seg, hp.loc⟩

lemma reaches_nominal (hp : Strike a i (a.beam i).o x) :
    s.Reaches (spot (r.vertex s i)) x := by
  rw [← h.seed_eq]
  exact h.reaches hp

lemma reaches_event (i : Bool) : s.Reaches (spot (r.vertex s i)) r.event :=
  h.reaches_nominal ⟨h.labels i, (h.point_hi i).le, h.fire_event i⟩

lemma unique (hp : Strike a i (a.beam i).o x) (hz : s.Reaches (spot z) x)
    (hz' : s.Reaches (spot z) r.event)
    (hne : (r.vertex s i).label s ≠ z.label s)
    (side : 0 ≤ (x 0 - (r.p i).time) * (r.time - (r.p i).time)) :
    x = r.event := by
  apply h.lobby.not_two h.good _ (h.reaches_nominal hp) (h.reaches_event i) hz hz' side hne
  rw [spot]
  simpa using (h.launch i).tube_mem

lemma aim_cont (ht : t ≤ (a.beam i).hi) :
    ContinuousAt (fun v : Pt × ℝ => aim a i v.1 v.2) ((a.beam i).o, t) := by
  have g : ContinuousAt (seed a i) (a.beam i).o :=
    (Z.seed_reg ((h.beam i).launch (h.labels i))).continuousAt
  have j := (h.can (h.labels i) ht).cont.comp_of_eq
    ((g.comp_of_eq (continuousAt_fst (p := ((a.beam i).o, t))) rfl).prodMk continuousAt_snd) rfl
  exact j

omit [c.Ready] in
lemma gradient (hp : Strike a i p x) (hne : x 0 ≠ p 0) :
    grad4 (a.phase i) x = -(aim a i p (x 0)).q s.glass := by
  have b := beam_grad ((h.beam i).decodes _ hp.label _ hp.time hne)
  exact (congrArg (grad4 (a.phase i)) hp.loc.symm).trans b

lemma oblique (hp : Strike a i p x) (hq : Strike a j q x) (hne : x 0 ≠ p 0)
    (hne' : x 0 ≠ q 0) (hd : (seed a i p).label s ≠ (seed a j q).label s) :
    (s.glass x).inv.bil (grad4 (a.phase i) x) (grad4 (a.phase j) x) ≠ 0 := by
  rw [h.gradient hp hne, h.gradient hq hne', Mat.bil_neg_left, Mat.bil_neg_right, neg_neg]
  have f : (seed a i p).Joins s.glass s.clear (aim a i p (x 0)) := (h.can hp.label hp.time).joins
  have g : (seed a j q).Joins s.glass s.clear (aim a j q (x 0)) := (h.can hq.label hq.time).joins
  apply ray_oblique h.good f.symm.can.ne g.symm.can.ne hp.loc hq.loc
  · rw [← hp.loc]
    exact f.symm.start
  · rwa [(f.subset clear_tube).label_eq h.good, (g.subset clear_tube).label_eq h.good]

lemma strike_lim (i : Bool) {D : Type*} {l : Filter D} {f g : D → Pt}
    (hf : Tendsto f l (𝓝 (a.beam i).o)) (hg : Tendsto g l (𝓝 x)) :
    ∀ᶠ y in l, Strike a i (f y) (g y) → Strike a i (a.beam i).o x := by
  have ht : Tendsto (fun y => g y 0) l (𝓝 (x 0)) := (continuous_apply 0).continuousAt.tendsto.comp hg
  rcases le_or_gt (x 0) (a.beam i).hi with e | e
  · by_cases he : (aim a i (a.beam i).o (x 0)).1 = x
    · exact Eventually.of_forall fun _ _ => ⟨h.labels i, e, he⟩
    · have t := (h.aim_cont e).fst.tendsto.comp (hf.prodMk_nhds ht)
      have miss := (t.prodMk_nhds hg).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)
      exact miss.mono fun _ h hp => (h hp.loc).elim
  · filter_upwards [ht.eventually (lt_mem_nhds e)] with y hy hp
    exact (not_le.mpr hy hp.time).elim

/-! ## Probe-probe encounters -/

/-- Near nominal launches, any actual intersection avoids either vertex.
Otherwise let the labels return to nominal ones. At a vertex we can apply
the one-sided uniqueness lemma `not_two` between here and the event. -/
lemma apart_clock (distinct : (r.vertex s i).label s ≠ (r.vertex s j).label s) :
    ∀ᶠ pq in 𝓝 ((a.beam i).o, (a.beam j).o), ∀ x : Pt,
      Strike a i pq.1 x → Strike a j pq.2 x → x 0 ≠ pq.1 0 := by
  let x := fun pq : Pt × Pt => (seed a i pq.1).1
  have hx : Tendsto x (𝓝 ((a.beam i).o, (a.beam j).o)) (𝓝 (r.vertex s i).1) :=
    continuousAt_fst.tendsto.comp ((h.seed_lim i).comp continuousAt_fst)
  filter_upwards [h.strike_lim i continuousAt_fst hx, h.strike_lim j continuousAt_snd hx]
    with pq hi hj y hp hq e
  have loc : x pq = y := by
    have g := hp.loc
    rw [aim, show y 0 = (seed a i pq.1).time from e, Z.atTime_time] at g
    exact g
  subst y
  have meet := h.unique (hi hp) (h.reaches_nominal (hj hq)) (h.reaches_event j) distinct
    (by rw [show (r.vertex s i).1 0 = _ from Trip.vertex_time, sub_self, zero_mul])
  exact (h.times_ok i left_mem_uIcc).2 (by rw [h.clock]; exact congrFun meet.symm 0)

lemma seed_label (i : Bool) : Tendsto (fun p => (seed a i p).label s)
    (𝓝 (a.beam i).o) (𝓝 ((r.vertex s i).label s)) := by
  have m := (h.launch i).flying h.good h.lobby
  have g := h.good.airLabel_reg (m.pilot.tube_mem h.good) (h.launch i).ne
  have j := (g.continuousAt.comp_of_eq ((Z.cont_time (z := r.vertex s i)).prodMk Z.cont_phase)
    rfl).tendsto.comp (h.seed_lim i)
  exact j

end Wired

lemma step_diff (k n : ℤ) : s.step (n-k) (s.step k x) = s.step n x := by
  unfold step
  rw [add_assoc, ← X.cons_add, Int.cast_sub, add_zero]
  rw [← add_mul, add_sub_cancel]

lemma Sync.slab {T : ℝ} {k n : ℤ} (h : Sync s .forward T z w)
    (hs : 0 < s.L) (hx : |x 0| ≤ s.L / 2)
    (hk : s.Reaches (spot z) (s.step k x))
    (hn : s.Reaches (spot w) (s.step n x)) :
    k = 0 ∧ n = 0 ∧ |x 0| < s.L / 3 := by
  obtain ⟨e, g⟩ := h _ (n-k) hk (by rw [step_diff]; exact hn) (by simp)
  obtain rfl : n = k := sub_eq_zero.mp e
  have ht := g rfl
  rw [step, Pi.add_apply, X.cons_zero] at ht
  have d : |(n : ℝ)| < 1 := by
    rw [abs_lt]
    rw [abs_lt] at ht
    rw [abs_le] at hx
    constructor <;> apply lt_of_mul_lt_mul_right _ hs.le <;> linarith only [hs, hx, ht]
  obtain rfl : n = 0 := by
    have : |n| < 1 := by exact_mod_cast d
    rw [abs_lt] at this
    omega
  exact ⟨rfl, rfl, by simpa using ht⟩

lemma little {A : Type*} [PseudoMetricSpace A] {p : A} {P : A → Prop}
    (hp : ∀ᶠ x in 𝓝 p, P x) : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ x, dist x p ≤ d → P x := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with d hd x hx
  exact h (Metric.mem_closedBall.mpr (hx.trans (le_of_lt hd)))

lemma narrow (hv : 0 < v) : ∀ᶠ w in 𝓝[>] 0, w ≤ v :=
  mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hv)

lemma Wired.resize_pair [c.Ready] (h : Wired R m r a) :
    ∀ᶠ v in 𝓝[>] 0, (resize a v).Pair := by
  have swap : Tendsto Prod.swap (𝓝 ((a.beam false).o, (a.beam true).o))
      (𝓝 ((a.beam true).o, (a.beam false).o)) := continuous_swap.continuousAt
  have h₀ := (h.apart_clock h.distinct).and (swap.eventually (h.apart_clock h.distinct.symm))
  have h₁ := ((h.seed_lim false).prodMap_nhds (h.seed_lim true)).eventually h.pair
  have h₂ := ((h.seed_label false).prodMap_nhds (h.seed_label true)).eventually
    ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h.distinct)
  filter_upwards [h.smaller, little ((h₀.and h₁).and h₂), Prepare.narrow h.wpos] with v g l hv
  refine ⟨g.deck, g.testable, g.wpos, fun x hx ht => ?_⟩
  change ∀ i, x ∈ a.tubes i v at ht
  obtain ⟨k, p, hp, sp⟩ := echo hv (ht false)
  obtain ⟨n, q, hq, sq⟩ := echo hv (ht true)
  obtain ⟨⟨ha, hs⟩, hd⟩ := l (p, q) (by rw [Prod.dist_eq]; exact max_le hp.2 hq.2)
  obtain ⟨rfl, rfl, slab⟩ := hs.slab h.good.pos hx (h.reaches sp) (h.reaches sq)
  rw [step_zero] at sp sq
  have np := ha.1 x sp sq
  have nq := ha.2 x sq sp
  refine ⟨slab, ?_, h.oblique sp sq np nq hd⟩
  rintro (_ | _)
  · exact ⟨sp.time, p, hp, sp.loc, np⟩
  · exact ⟨sq.time, q, hq, sq.loc, nq⟩

/-! ## Encounters on the listening arc -/

namespace Wired
variable (h : Wired R m r a)
include h

lemma arc_reaches (ht : t ∈ r.times m a.F) :
    s.Reaches (spot (r.listen s r.T)) (r.listen s t).1 :=
  ((h.route.listen t ht).joins.subset inter_subset_right).reaches

lemma arc_cont (ht : t ∈ r.times m a.F) :
    ContinuousAt (r.listen s) t := (h.route.can ht).cont_t

variable [c.Ready]

lemma arc_unique (ht : t ∈ r.times m a.F) (hp : Strike a i (a.beam i).o (r.listen s t).1) :
    t = r.time := by
  have g := h.arc_reaches h.route.time_mem
  rw [Trip.listen_time] at g
  have side : 0 ≤ (t - (r.p i).time) * (r.time - (r.p i).time) := by
    cases m
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (le_trans ht (le_of_lt (h.valid.probes i).time)))
        (sub_nonpos.mpr (le_of_lt h.valid.before_vertex))
    · exact mul_nonneg
        (sub_nonneg.mpr (le_trans (le_of_lt (h.valid.probes i).time) ht.1))
        (sub_nonneg.mpr (le_of_lt h.valid.before_vertex))
  have tm : (r.listen s t).1 0 = t := Trip.time_listen
  have u := h.unique hp (h.arc_reaches ht) g (h.apart i) (by rwa [tm])
  rw [← tm, u]

/-- If a probe meets the arc, Sync leaves a compact range of possible
meeting times. As the probe aperture shrinks, these accumulate only at
event time, by one-sided uniqueness. -/
lemma arc_local (P : ℝ → Prop) (hP : ∀ᶠ t in 𝓝 r.time, P t) :
    ∀ᶠ v in 𝓝[>] 0, ∀ (i : Bool), ∀ t ∈ r.times m a.F,
      (r.listen s t).1 ∈ a.tubes i v → P t := by
  obtain ⟨K, hk, hsub, hback⟩ : ∃ K, IsCompact K ∧ K ⊆ r.times m a.F ∧
      ∀ t ∈ r.times m a.F, (m = .forward → |t| < s.L / 3) → t ∈ K := by
    cases m
    · exact ⟨Icc (-(s.L / 3)) r.T, isCompact_Icc, Icc_subset_Iic_self,
        fun _ ht hm => ⟨(abs_lt.mp (hm rfl)).1.le, ht⟩⟩
    · exact ⟨Icc r.T a.F, isCompact_Icc, Subset.rfl, fun _ ht _ => ht⟩
  rw [eventually_all]
  intro i
  have j : ∀ᶠ p in 𝓝 (a.beam i).o, ∀ t ∈ K, Strike a i p (r.listen s t).1 → P t := by
    refine hk.eventually_forall_of_forall_eventually fun t ht => ?_
    by_cases e : t = r.time
    · subst t
      exact (continuousAt_snd.eventually hP).mono fun _ g _ => g
    · filter_upwards [h.strike_lim i continuousAt_fst
        ((h.arc_cont (hsub ht)).fst.comp_of_eq continuousAt_snd rfl)] with y g hp
      exact (e (h.arc_unique (hsub ht) (g hp))).elim
  have g := (tendsto_const_nhds.prodMk_nhds (h.seed_lim i)).eventually (h.arc i)
  filter_upwards [little (g.and j), Prepare.narrow h.wpos] with v hv vd t ht hx
  obtain ⟨n, p, hp, q⟩ := echo vd hx
  obtain ⟨synchronous, loc⟩ := hv p hp.2
  have tm : (r.listen s t).1 0 = t := Trip.time_listen
  obtain ⟨rfl, u⟩ := synchronous _ _ (h.arc_reaches ht) (h.reaches q)
    (by rw [tm]; rintro rfl; exact ht.1)
  rw [tm] at u
  rw [step_zero] at q
  exact loc t (hback t ht u) q

lemma focus (ε : ℝ) (he : 0 < ε) : ∃ b, a.Focused m r ε b := by
  have hj : ∀ᶠ t in 𝓝 r.time, ∀ i, (r.listen s t).1 ∈ interior (a.punct i (a.w/2)) := by
    rw [eventually_all]
    intro i
    apply (h.arc_cont h.route.time_mem).fst.eventually
    apply isOpen_interior.mem_nhds
    dsimp only
    rw [Trip.listen_time]
    exact ((h.beam i).mono (half_lt_self h.wpos).le).punct_interior
      (half_pos h.wpos) (h.event_punct i) (h.point_hi i)
  have ht : ∀ᶠ t in 𝓝 r.time, |t| < s.L / 3 :=
    continuousAt_id.abs.eventually (gt_mem_nhds h.time)
  have ha : ∀ᶠ t in 𝓝 r.time, |t-r.time| < ε := Metric.ball_mem_nhds _ he
  obtain ⟨v, hv, u⟩ := ((h.arc_local _ (ha.and (ht.and hj))).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (div_pos h.wpos (by norm_num : (0 : ℝ) < 4))))).exists
  refine ⟨v/2, half_pos u.1, by linarith only [u.2], ?_⟩
  rw [mul_div_cancel₀ _ two_ne_zero]
  exact hv

lemma radius : ∃ d > (0 : ℝ), ∀ (i : Bool) (z w : Z),
    dist z (r.listen s r.T) ≤ d → dist w (r.vertex s i) ≤ d →
      Sync s m r.T z w ∧ s.Reaches (spot w) w.1 := by
  have h₁ : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ (i : Bool) (z w : Z),
      dist z (r.listen s r.T) ≤ d → dist w (r.vertex s i) ≤ d →
      Sync s m r.T z w ∧ Launch R w := by
    rw [eventually_all]
    intro i
    filter_upwards [little (h.arc i), little (h.launch i).near] with d hd g z w hz hw
    exact ⟨hd (z, w) (by rw [Prod.dist_eq]; exact max_le hz hw), g w hw⟩
  obtain ⟨d, hd, pos⟩ := (h₁.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  refine ⟨d, pos, fun i z w hz hw => ?_⟩
  have g := hd i z w hz hw
  have f := g.2.flying h.good h.lobby
  exact ⟨g.1, (show w.Joins s.glass s.clear w from
    ⟨f.can_lt h.good (f.gt h.good), Z.atTime_time⟩).reaches⟩

/-- Uniformly on a past tail tube there are no strikes; nor even
*near* vertices, since launching with a slight displacement would then
produce a forbidden tail meeting. -/
lemma tail : ∀ᶠ v in 𝓝[>] 0, m = .forward →
    ∃ U ∈ 𝓝 r.z, ∃ t d, 0 < d ∧
    ∀ z ∈ tailTube s U t, z.1 ∈ interior a.arena ∧ ∀ i,
      z.1 ∉ a.tubes i v ∧ ∀ y ∈ (a.job i).vertices v, d ≤ dist z.1 y := by
  obtain ⟨d, pos, hd⟩ := h.radius
  have small : ∀ᶠ v in 𝓝[>] 0, ∀ (i : Bool), ∀ p ∈ Labels (a.beam i).o v,
      dist (seed a i p) (r.vertex s i) ≤ d/2 := by
    rw [eventually_all]
    intro i
    filter_upwards [little ((h.seed_lim i).eventually
      (Metric.closedBall_mem_nhds _ (half_pos pos)))] with v hv p hp
    exact hv p hp.2
  filter_upwards [Prepare.narrow h.wpos, small] with v hv hs
  rintro rfl
  let U := {z | Pass s R .forward z r.T ∧ dist (z.atTime s.glass r.T) (r.listen s r.T) ≤ d}
  have hu : U ∈ 𝓝 r.z := h.valid.pass.near.and
    (h.valid.pass.can.cont_z.eventually (Metric.closedBall_mem_nhds _ pos))
  refine ⟨U, hu, min r.T (-(s.L / 3)), d/2, half_pos pos, ?_⟩
  rintro z ⟨u, ⟨hu, hu'⟩, t, ht, rfl⟩
  let x := (u.atTime s.glass t).1
  have g := hu.join_before h.good h.lobby ((covers_deck h.deck).inter covers_clear) (le_min_iff.mp ht).1
  have gt : x 0 ≤ -(s.L / 3) := (show x 0 = t from Z.time_atTime) ▸ (le_min_iff.mp ht).2
  refine ⟨h.mem g.symm.start, fun i => ?_⟩
  have forbidden (w : Z) (hw : dist w (r.vertex s i) ≤ d) (n : ℤ)
      (e : s.Reaches (spot w) (s.step n x)) : False := by
    have f := (hd i _ w hu' hw).1 x n (g.subset inter_subset_right).reaches e (by simp)
    exact (abs_lt.mp (f.2 rfl)).1.not_ge gt
  constructor
  · intro tube
    obtain ⟨n, p, hp, q⟩ := echo hv tube
    exact forbidden (seed a i p) ((hs i p hp).trans (half_lt_self pos).le) n (h.reaches q)
  · rintro y ⟨_, n, t', e, ht'⟩
    change |t' - (a.beam i).o 0| ≤ v at ht'
    obtain ⟨p, hp, rfl⟩ := labels_times (h.beam i).center ht'
    change s.step (-n) y = (seed a i p).1 at e
    by_contra! bad
    let w : Z := (s.step (-n) x, (seed a i p).2)
    have near : dist w (seed a i p) ≤ d/2 := by
      rw [Prod.dist_eq]
      dsimp only [w]
      rw [dist_self, ← e, step, step, dist_add_right]
      exact max_le bad.le (half_pos pos).le
    have hw : dist w (r.vertex s i) ≤ d :=
      (dist_triangle _ _ _).trans ((add_le_add near (hs i p hp)).trans (by rw [add_halves]))
    exact forbidden w hw (-n) (hd i _ _ hu' hw).2

lemma resize_good : ∀ᶠ v in 𝓝[>] 0, (resize a v).Good R m r := by
  filter_upwards [h.resize_pair, h.tail, h.smaller] with v hp ht g
  exact
    { toPair := hp
      valid := g.valid
      matched := g.matched
      grad := g.grad
      far := g.route.far
      event := by simpa using g.heard (g.route.listen _ g.route.time_mem)
      event_punct := g.event_punct
      lobby_mem := g.route.lobby_mem
      far_mem := g.route.far_mem
      listen t ht := g.heard (g.route.listen t ht)
      probe i t ht := ⟨g.heard (g.route.probe i t (g.valid.interval ht)), g.probe_punct i ht⟩
      focus := g.focus
      tail := ht }

end Wired

end Prepare

-- end internal

variable {c : Source.Config} {s : Station c}

/-- Mount two single-probe jobs with the interaction geometry needed
for the beats in [V] J. The period can be tiled by any sufficiently
large factor (e.g., a large prime). The profile box can be required
to contain any given compact off-axis box, e.g., for controls. -/
public theorem trip_prepares [c.Ready] {R : ℝ} {m : Mode} {r : Trip}
    (hs : s.Good) (hl : s.Lobby R) (hr : r.Valid s R m) :
    ∀ᶠ n in atTop, ∀ B : Set (X 3), IsCompact B → (∀ x ∈ B, X.tail x ≠ 0) →
      ∃ a : Setup (s.tile n), a.Good R m r ∧ B ⊆ a.box := /-impl-/ by
  filter_upwards [Prepare.Base.calm_tile ⟨hs, hl, hr⟩] with n h B hc ho
  obtain ⟨a, w, sub⟩ := h.wire B hc ho
  obtain ⟨_, g⟩ := w.resize_good.exists
  exact ⟨_, g, sub⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
