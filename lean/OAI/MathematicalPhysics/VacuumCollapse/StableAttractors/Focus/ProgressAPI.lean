module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Track

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.NotesAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.MusicAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.RouteAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Health -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Neighbors -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.CodesAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailWorldTail -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondConicVoiceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Eval -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Starting the focused recurrence; linear probes

Part of the construction based on [V] §K (linear probes as in [V] §J).
The world runs on a two-track partial
order of ticks `⟨n, δ⟩`: primal if `δ=false`, variation if `δ=true`.
Four API results, in order:

* `Track.begin_pinned` for the scenarios that will use pinning (here
  only initializing the primal solution);
* `Track.Testing.start`, `Track.Testing.advance` for the linear probe;
* `World.Single.partner` to get a second probe in quadrature.

Compare `Progress` and `World` for predicates.

The file doubles as a guide through the probe construction; see sections
below. We piggyback on the general recurrence step of odd order to build
the probe, with a specific support pattern:

* Around a primal solution at rest, variations at harmonics `±1`
  suffice: project to these harmonics after solving.
* Phase translations are symmetries. In fact projection and quadrature
  rotation can both be treated with scalar masks on harmonics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
noncomputable section

open Set

-- begin internal

open Filter Topology ER Gauge Veil Rows
open Corner hiding Pt W Allowed

variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
    {pin : Bool} {b : ℝ} {u : ℋ (Harp j)} {w d : ℋ (World j)}
    {s : Track j} {z e : Tick} {t : Tone}

variable {n : ℕ}
open World (Allowed)

namespace Floor

/-! ## Setup

For both the launch and the entire probe: zero target and no chord, ink,
or phase above the base. The macro constraints (`read`, `dug`) follow
readily given the appropriate absence of lower amplitudes for `read`.
The background of each corner coil agrees with the one at rest.
-/

def Still (w : World j) : Prop :=
  ∀ z : Tick, z ≠ 0 → (w z).chord = 0 ∧ (w z).ink = 0 ∧ (w z).phase = 0

lemma eqOn_of_eq {α β : Type} {f g : α → β} {s : Set α} (e : f = g) : EqOn f g s :=
  fun _ _ => congrFun e _

/-- Copy out fork data from coils at tick `z`. -/
def page (Q : j.Id → Coil) (z : Tick) (i : j.Id) (_n : ℤ) : Fork :=
  fun f k => fun m => cell z.n m z.δ (Q i (.front f k))

lemma front_page (w : World j) {Q : j.Id → Coil}
    (eq : (w t.tick).fork = page Q t.tick)
    (i : j.Id) (n : ℤ) (f : Face) (l : Front) :
    coef t (w.coil i n (.front f l)) = coef t (Q i (.front f l)) := by
  rw [World.coil_front, eq]
  exact cell_self _ _

structure Setup (s : Track j) (w : ℋ (World j)) : Prop where
  fit : s.Fits
  null : Ev (s.r = Target.zero)
  healthy : s.Healthy w
  still : Ev (Still w)

def rest (v : j.Venue) (b : ℝ) (i : j.Id) := Coil.rest (v.hub i b)

namespace Setup

variable [c.Ready] (h : Setup s w)
include h

lemma read
    (ha : Ev (∀ t : Tone, t.tick ≤ z → t.n + 4 ≤ z.n →
      (t.δ = false ∨ Even t.n) → w.scroll.A t = 0)) :
    Ev (World.Reads s.r w z) := by
  evt [ha, h.null, h.still, h.healthy.neat, h.healthy.ink] with ha hr hs hn hi
  rw [hr, World.Reads]
  by_cases hz : z = 0
  · rw [hz, hn.codes_zero h.fit.ground h.fit.sound]
    exact hi
  exact (hs z hz).2.1.trans
    (hn.codes_probe h.fit.ground h.fit.sound z hz
      (fun y _ ne => congrArg Chord.slots (hs y ne).1)
      (fun y _ ne => eqOn_of_eq (congrArg Chord.metric (hs y ne).1))
      (fun y _ _ ht => eqOn_of_eq (hs y (by rintro rfl; exact Bool.false_ne_true ht)).2.2)
      (fun t a b c => eqOn_of_eq (ha t a b c))).symm

lemma dug (z : Tick) : World.Dug s.K w z :=
  h.fit.ground.dug_quiet h.healthy.chord
    (fun _ _ ne => h.still.mono fun g => (g _ ne).1)

lemma bg (i : j.Id) (n : ℋ ℤ) (l : BG) (t : Tone) :
    Ev (coef t (w.coil i n (.bg l)) = coef t (rest s.v s.b i (.bg l))) := by
  evt [h.still, h.healthy.shape] with hs hw
  refine hw.bg_rest h.fit.toScene s.b (fun ne => ?_) i n l
  exact ⟨(hs _ (mt Tone.tick_eq_zero.mp ne)).1, (hs _ (mt Tone.tick_eq_zero.mp ne)).2.1⟩

lemma page_coef (page_eq : Ev ((w t.tick).fork = page (rest s.v s.b) t.tick))
    (i : j.Id) (k : ℋ ℤ) (l : Strand) :
    Ev (coef t (w.coil i k l) = coef t (rest s.v s.b i l)) := by
  cases l with
  | bg l => exact h.bg i k l t
  | front f l => exact page_eq.mono fun e => front_page w e i k f l

lemma eik (t : Tone) : Ev (World.Eik s.v w t) :=
  (h.healthy.shape.and h.still).mono fun g =>
    g.1.quiet_eik h.fit.toScene (fun _ _ => g.2 _)

lemma calm_wave
    (lower : Ev (∀ i : Tone, i.tick < t.tick → w.scroll.A i = 0))
    (top : t.k ≠ 0 → Ev (w.scroll.A t = 0)) :
    Ev (World.Wave s.v w t) := by
  have top : Ev (t.k ≠ 0 → w.scroll.A t = 0) :=
    Ev.imp_iff.mpr fun h => top (Ev.const_iff.mp h)
  have hb : s.b < j.w/2 := by linarith only [h.fit.width.2, h.fit.sound.pos]
  evt [lower, top, h.still, h.healthy.shape, h.healthy.dark hb] with low top hs sh dark
  refine sh.quiet_wave h.fit.toScene (fun _ _ => hs _) low dark (fun ne => ?_)
  rw [top ne]
  exact h.fit.toScene.null_amp

end Setup

/-! ## Programming the first packet

Common to both starts, at the track's insertion tick `s.e`.

1. Start blank on the exterior apart from the given base chord, ink,
   and a fundamental phase. For the corner data, literally copy
   rest pages at lower ticks (important to share with other worlds) and
   a coil launch page at insertion.
2. Add exterior notes at insertion using the loader of `NotesAPI`
   (homogeneous insertion: we start from a quiet world).
3. This gives the `FirstPass` invariant. The (`Opening`, `Runs`)
   claims through insertion follow:
   * the packet prescription (`enters`) at negative harmonics by
     conjugation;
   * coil claims (`staged`) by comparison with launched coils:
     through insertion we agree on zones, even though we use literal
     rest pages below;
   * sync, now that both launch prescriptions
     hold;
   * wave at lower ticks, and insertion mean, by quietness. Similarly
     the other macro and eikonal equations are the quiet case.
-/

/-- Blank except base, plus rest/selected fork pages. -/
def blank (φ : ScalF) (z : Tick) (fork : j.Id → ℤ → Fork) : Leaf j :=
  ((if z = 0 then j.chord else 0),
    (if z = 0 then j.ink else 0),
    (if z = 0 then φ else 0), 0, fork)

def table (v : j.Venue) (b : ℝ) (e : Tick) (φ : ScalF) (Q : j.Id → Coil) : World j :=
  fun z => blank φ z
    (if z < e then page (rest v b) z else if z = e then page Q z else 0)

structure Base (v : j.Venue) (K : Scale) (φ : ℋ ScalF) : Prop where
  phase : ClearPhase v K φ
  beat : Ev (Fundamental v φ ∧ Scroll.Repeat v false φ)

lemma blank_ok [c.Ready] (hf : s.Fits) {φ : ℋ ScalF} (hb : Base s.v s.K φ)
    {fork : ℋ (j.Id → ℤ → Fork)} (echo : Ev (Echoing j (s.pin && z.δ) fork)) :
    s.Safe z (blank φ z fork) := by
  unfold blank
  by_cases hz : z = 0
  · subst z
    simp only [ite_eq_left]
    obtain ⟨apt, b⟩ := hf.ground.chord s.K
    refine ⟨⟨apt, ?_, ?_, fun _ => Ev.all fun h => (h rfl).elim⟩, hf.ground.ink _ _,
      ⟨hb.phase, ?_, ?_⟩, Notes.Suitable.disk.zero, echo⟩
    · exact Ev.all fun h => (Nat.not_odd_zero h).elim
    · simp only [Tick.δ_zero, Bool.and_false]
      exact Ev.all b
    · exact Ev.all fun h => (Nat.not_odd_zero h).elim
    · simp only [Tick.δ_zero, Bool.and_false]
      exact hb.beat.mono And.right
  · simp only [ite_eq_right hz]
    exact ⟨Chord.Suitable.disk.zero, Ink.Suitable.disk.zero, SuitablePhase.disk.zero,
      Notes.Suitable.disk.zero, echo⟩

lemma no_pin (h : z ≤ s.e) : (s.pin && z.δ) = false := by
  exact (show ∀ a b : Bool, a ≤ b → (!b && a) = false by decide) _ _ h.2

lemma end_table (v : j.Venue) (b : ℝ) (e : Tick) (φ : ScalF) (Q : j.Id → Coil) :
    (table v b e φ Q).Ends e := by
  intro z h
  have ne : z ≠ 0 := fun he => h (he ▸ Tick.zero_le _)
  rw [table, ite_eq_right (fun e => h e.le), ite_eq_right (fun e => h e.le), blank]
  simp only [ite_eq_right ne]
  rfl

lemma table_ok [c.Ready] (hf : s.Fits) {φ : ℋ ScalF} (hb : Base s.v s.K φ)
    (Q : ℋ (j.Id → Coil)) :
    s.Healthy (table s.v s.b s.e φ Q) := by
  have pool : World.Pool s.v s.K s.pin s.b (table s.v s.b s.e φ Q) := by
    refine World.Pool.disk.zero.modify (finite_Iic s.e) (Ev.all (end_table _ _ _ _ _)) ?_
    intro z hz
    refine blank_ok hf hb ?_
    rw [no_pin hz]
    refine Ev.all fun i n => ?_
    split
    · rfl
    split <;> rfl
  refine ⟨pool.safe, pool.finite, pool.depth, ?_, ?_, ?_⟩
  all_goals simp only [table, blank, ite_eq_left]
  · exact Ev.all rfl
  · exact Ev.all rfl
  · exact hb.beat.mono And.left

lemma table_still (v : j.Venue) (b : ℝ) (e : Tick) (φ : ScalF) (Q : j.Id → Coil) :
    Still (table v b e φ Q) := by
  intro z hz
  simp only [table, blank, ite_eq_right hz]
  exact ⟨rfl, rfl, rfl⟩

lemma tip_ok [c.Ready] (hf : s.Fits) (i : j.Id) : Tip.OK (s.v.hub i s.b) s.K s.e (s.v.tip s.u i) :=
  (hf.sound.voice hf.ground.deck).tip_OK hf.harp i _

def rocket (s : Track j) [Cur] (i : j.Id) : Coil :=
  Coil.launch (s.v.hub i s.b) s.K.val s.e (s.v.tip s.u i)

def Entrance (v : j.Venue) (u : Harp j) (t : Tone) (f : Verse) :=
  ∀ i n, EqOn (f ∘ j.echo n) (v.strum u i t.k) (v.band i (2*j.w))

structure FirstPass (s : Track j) (w : ℋ (World j)) : Prop extends Setup s w where
  quiet : Ev (∀ t : Tone, t.tick ≠ s.e → w.scroll.A t = 0)
  song : s.Singing w s.e
  ent (t : Tone) (_ : t ∈ keys s.e) : Ev (Entrance s.v s.u t (w.scroll.A t))
  lower (z : Tick) (_ : z < s.e) : Ev ((w z).fork = page (rest s.v s.b) z)
  launch : Ev ((w s.e).fork = page (rocket s) s.e)
  ends : Ev (w.Ends s.e)

lemma Setup.insert [c.Ready] (h : Setup s w) (mute : Ev (∀ t, w.scroll.A t = 0)) :
    ∃ d : ℋ (World j), s.Healthy d ∧ Ev (World.Score s.e w d) ∧ s.Singing d s.e ∧
      ∀ t ∈ keys s.e, Ev (Entrance s.v s.u t (d.scroll.A t - w.scroll.A t)) := by
  refine load h.fit h.healthy h.fit.pos (fun t => Entrance s.v s.u t) (fun t ht => ?_)
  obtain ⟨g, fine, tr, both⟩ := h.fit.melody h.healthy t (mem_keys.mp ht).1
  refine ⟨g, ⟨fine, ?_⟩, tracks_add h.fit (mute.mono fun p => p _) tr, ?_, ?_⟩
  · simpa only [no_pin le_rfl] using both.mono And.left
  · have wave : Ev (World.Wave s.v w t) :=
      h.calm_wave (mute.mono fun p i _ => p i) (fun _ => mute.mono fun p => p _)
    exact (wave.and both).mono fun p => Or.inr ⟨p.1, p.2.2.1⟩
  · exact both.mono fun p i n _ hx =>
      p.2.2 i n (Skein.band_mono (by linarith only [h.fit.sound.pos]) hx)

lemma still_score {w d : World j} (sco : World.Score z w d) (hs : Still w) :
    Still d := by
  intro y ne
  rcases eq_or_ne y z with rfl | off
  · rw [← sco.chord, ← sco.ink, ← sco.phase]
    exact hs _ ne
  · rw [← sco.off _ off]
    exact hs _ ne

lemma program [c.Ready] (hf : s.Fits) (h0 : Ev (s.r = Target.zero))
    {φ : ℋ ScalF} (hb : Base s.v s.K φ) :
    ∃ w : ℋ (World j), FirstPass s w ∧
      Ev (∀ z ≠ s.e, table s.v s.b s.e φ 0 z = w z) := by
  have h : Setup s (table s.v s.b s.e φ (rocket s)) :=
    ⟨hf, h0, table_ok hf hb _, Ev.all (table_still _ _ _ _ _)⟩
  obtain ⟨w, hw, score, song, ent⟩ := h.insert (Ev.all fun _ => rfl)
  refine ⟨w, ⟨⟨hf, h0, hw, (score.and h.still).mono fun p => still_score p.1 p.2⟩,
    ?_, song, ?_, ?_, ?_, ?_⟩, ?_⟩
  · evt [score] with g
    intro t off
    rw [World.A_eq, ← g.off _ off]
    rfl
  · intro t ht
    evt [ent t ht] with e
    change Entrance _ _ _ (_ - 0) at e
    simpa only [sub_zero] using e
  · intro z hz
    evt [score] with g
    rw [← g.off _ hz.ne, table, ite_eq_left hz]
    rfl
  · evt [score] with g
    rw [← g.fork, table, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    rfl
  · evt [score] with g
    intro z hz
    rw [← g.off _ (fun e => hz e.le)]
    exact end_table _ _ _ _ _ z hz
  · evt [score] with g
    intro z hz
    rw [← g.off _ hz, table, table, ite_eq_right hz, ite_eq_right hz]

namespace FirstPass
variable [c.Ready] (h : FirstPass s w)
include h

lemma enters (ht : t.tick = s.e) (i : j.Id) (n : ℋ ℤ) :
    Ev (EqOn (w.scroll.A t ∘ j.echo n) (s.v.strum s.u i t.k)
      (s.v.exterior ∩ (j.beam i).tube j.G (2*j.w))) := by
  have hw : 2 * j.w ≤ 32 * j.w := by linarith only [h.fit.sound.pos]
  have lab {x} (hx : x ∈ s.v.band i (2*j.w)) : Label ((j.beam i).dec x) :=
    ((Skein.play h.fit.toScene).atBand hw hx).near_label.self_of_nhds
  rcases lt_trichotomy 0 t.k with hk | hk | hk
  · exact (h.ent t (mem_keys.mpr ⟨ht, hk⟩)).mono fun e => e i n
  · evt [(h.healthy.safe t.tick).notes.mean, h.fit.harp.mean i] with m u
    intro x hx
    simp only [Function.comp_apply, World.A_eq, Job.Venue.strum, ← hk, m, u _ (lab hx), blend.zero]
    rfl
  · evt [h.ent t.opp (by simp [ht, hk]), h.fit.harp.real i t.k, h.healthy.shape] with g real sh
    intro x hx
    apply star_injective
    have e := g i n hx
    simp only [Function.comp_apply, sh.opp t, Job.Venue.strum, Tone.k_opp,
      real _ (lab hx), blend.conj] at e
    exact e

lemma staged (i : j.Id) (n : ℋ ℤ) :
    Coil.Works (s.v.hub i s.b) s.K (w.coil i n) s.e ∧
    Coil.Starts (s.v.hub i s.b) (w.coil i n) s.e (s.v.tip s.u i) := by
  obtain ⟨works, starts⟩ := Coil.launch_spec (h.fit.hub i) h.fit.pos (tip_ok h.fit i)
  have eq : ∀ l t, t.tick ≤ s.e →
      Coil.Agrees (s.v.hub i s.b) (rocket s i) (w.coil i n) l t := by
    intro l t ht
    rcases ht.lt_or_eq with lt | top
    · exact strand_trans (starts.lower l t lt)
        (strand_symm ((h.page_coef (h.lower _ lt) i n l).mono eqOn_of_eq))
    · cases l with
      | bg l =>
        exact strand_trans (starts.quiet _ (by simp) t top)
          ((h.toSetup.bg i n l t).mono fun e => eqOn_of_eq e.symm)
      | front f k =>
        have page_eq : Ev ((w t.tick).fork = page (rocket s) t.tick) := top ▸ h.launch
        exact page_eq.mono fun e => eqOn_of_eq (front_page w e i n f k).symm
  exact ⟨Coil.Works.congr works (h.fit.hub i) eq, starts_replace starts eq⟩

lemma opening : s.Opening w where
  quiet z _ ne := h.still.mono fun hs =>
    ⟨(hs z ne).1, (hs z ne).2.2, (hs z ne).2.1⟩
  mute _ lt := h.quiet.mono fun hs => hs _ lt.ne
  enters _ ht := h.enters ht
  tip := tip_ok h.fit
  starts i n := (h.staged i n).2

lemma runs (z : Tick) (hz : z ≤ s.e) : s.Runs w z where
  reads := h.toSetup.read (h.quiet.mono fun hs t _ hi _ => hs t (by
    intro e
    rw [← t.tick_n, e] at hi
    have := hz.1
    omega))
  dug := h.toSetup.dug z
  eik t _ := h.eik t
  wave t eq := by
    have le := eq.trans_le hz
    by_cases fast : t.tick = s.e ∧ t.k ≠ 0
    · exact h.song.wave t fast.1 fast.2
    refine h.calm_wave (h.quiet.mono fun p i lt => p i (lt.trans_le le).ne) ?_
    exact fun k => h.quiet.mono fun p => p t (fun et => fast ⟨et, k⟩)
  incident t eq := by
    rcases (eq.trans_le hz).lt_or_eq with lt | top
    · refine World.incident_zero (h.quiet.mono fun p => p t lt.ne) ?_
      exact Ev.all (funext fun _ => funext fun _ => funext fun _ => by
        simp [Job.lead, lt.not_ge])
    · exact h.song.incident t top
  sync _ eq := h.fit.open_sync h.healthy h.opening (fun i n => (h.staged i n).1)
    (eq.trans_le hz)
  works i n := works_mono (h.staged i n).1 hz

end FirstPass

end Floor
open Floor

-- end internal

/-- Initiate through insertion. Data off insertion common to all
choices of launch controls. -/
public theorem Track.begin_pinned {c : Source.Config} [c.Ready] {j : Job c}
    (v : j.Venue) (K : Scale) :
    ∃ w₀ : ℋ (World j), ∀ u : ℋ (Harp j),
      let s : Track j := ⟨v, K, 0, ⟨j.order, false⟩, u, Target.zero⟩
      s.Funded →
      ∃ w : ℋ (World j), s.Healthy w ∧ s.Opening w ∧
        (∀ t ≤ s.e, s.Runs w t) ∧ Ev (w.Ends s.e) ∧
        Ev (∀ t ≠ s.e, w₀ t = w t) := /-impl-/ by
  by_cases scene : Scene v
  · obtain ⟨φ, clear, beat⟩ := scene.base_phase K
    refine ⟨table v 0 ⟨j.order, false⟩ φ 0, ?_⟩
    intro u s funded
    obtain ⟨w, h, eq⟩ := program funded.toFits (Ev.all rfl) ⟨clear, beat⟩
    exact ⟨w, h.healthy, h.opening, h.runs, h.ends, eq⟩
  · exact ⟨0, fun _ funded => False.elim (scene funded.toScene)⟩

-- begin internal

namespace Floor
/-! ## The probe invariant

`ProbeRun` through order `n`: includes `Setup`, sparsity outside
`Allowed` (only variation first harmonics can have exterior notes),
and corner `Rest` facts:

* primal agrees with rest through that order (on zones);
* all coils are globally fixed points of probe projection, i.e.
  forbidden variation coefficients **vanish identically**, not
  just on zones.

To recover `Solo` when the corner equations work and all higher
orders are blank, also need zone quietness properties. At a primal
tone these follow from rest. At a variation tone either use global
vanishing, or it's a first harmonic: here the slot laws give the
needed vanishing (for singular and outer chi components) because
the harmonic is nonzero.

At launch, insertion tick `⟨1, true⟩`: the only possible
harmonics there are ±1. Thus sparsity and fixed-point follow,
using that we even copied the exact lower rest pages (and thus,
e.g., the variation rest zeros at `⟨0, true⟩`).
-/

def Sparse (w : World j) := ∀ t, ¬ Allowed t → w.scroll.A t = 0

structure ProbeRun (s : Track j) (w : ℋ (World j)) (n : ℕ) : Prop extends Setup s w where
  test : s.Testing
  sparse : Ev (Sparse w)
  bed : s.Rest w n

structure Quiet (h : Hub) (q : Coil) (t : Tone) : Prop where
  amp (f : Face) (l : IdS) : ¬ Allowed t → Vanishes (f.zone h) (q.amp f l) t
  sing (f : Face) (l : IdS) : Vanishes (f.zone h) (q.sing f l) t
  chi (B : Branch) : t ≠ 0 → Vanishes h.punct (q.chi .outer B) t

lemma quiet_zero (h : Hub) (q : Coil) (drop : ∀ s, coef t (q s) = 0) : Quiet h q t :=
  ⟨fun _ _ _ _ _ => congrFun (drop _) _, fun _ _ _ _ => congrFun (drop _) _,
    fun _ _ _ _ => congrFun (drop _) _⟩

lemma quiet_rest {h : Hub} {q : ℋ Coil}
    (hr : ∀ l, Coil.Agrees h q (Coil.rest h) l t) : Ev (Quiet h q t) := by
  have all := Ev.forall_finite.mpr hr
  evt [all] with H
  refine ⟨?_, ?_, ?_⟩
  · intro f l _ x hx
    rw [Coil.amp, H _ hx]
    cases f <;> rfl
  · intro f l x hx
    rw [Coil.sing, H _ hx]
    cases f <;> rfl
  · intro B ne x hx
    rw [Coil.chi, H _ hx, Coil.rest, Face.const]
    simp [ne]

def Zeros (q : Coil) (t : Tone) := ∀ l, coef t (q l) = 0

lemma first_iff {q : Coil} :
    q.probe = q ↔ ∀ t : Tone, t.δ = true → ¬ Allowed t → Zeros q t := by
  constructor
  · intro e t ht dis l
    calc coef t (q l) = coef t (q.probe l) := by rw [e]
         _ = 0 := by
           simp only [Coil.probe, coef_mk]
           exact ite_eq_right (not_or_intro (by simp [ht]) (fun h => dis ⟨ht, h⟩))
  · intro g
    refine funext fun l => Rows.ext fun t => ?_
    simp only [Coil.probe, coef_mk]
    split
    · rfl
    · rename_i ha
      simp only [not_or, Bool.not_eq_false] at ha
      exact (g _ ha.1 (fun bad => ha.2 bad.2) l).symm

lemma quiet_allowed {h : Hub} {q : ℋ Coil} (hc : Coil.Works h K q t.tick)
    (ha : Allowed t) : Ev (Quiet h q t) := by
  have ne : t.k ≠ 0 := fun e => by simpa [e] using ha.2
  have slots : Ev (∀ f l, SlotLaw h q (.front f l) t) := by
    refine Ev.forall_finite.mpr fun f => Ev.forall_finite.mpr fun l => ?_
    cases f
    · exact (hc.outer t (le_refl t.tick)).slot l
    · exact (hc.inner t (le_refl t.tick)).slot l
  exact slots.mono fun hs => ⟨fun _ _ bad => False.elim (bad ha),
    fun f l => (hs f (.sing l)).2 ne, fun B _ => (hs .outer (.chi B)).2 ne⟩

def Corners (s : Track j) (w : ℋ (World j)) (z : Tick) :=
  ∀ (i : j.Id) (k : ℋ ℤ), Coil.Works (s.v.hub i s.b) s.K (w.coil i k) z

lemma Corners.mono {y : Tick} (h : Corners s w z) (le : y ≤ z) : Corners s w y :=
  fun i k => works_mono (h i k) le

namespace ProbeRun
variable (h : ProbeRun s w n)
include h

lemma quiet (hn : t.n ≤ n) (hc : Corners s w t.tick)
    (i : j.Id) (k : ℋ ℤ) : Ev (Quiet (s.v.hub i s.b) (w.coil i k) t) := by
  cases ht : t.δ
  · exact quiet_rest fun l => h.bed.primal i k l t ⟨hn, ht.le⟩
  · by_cases ha : Allowed t
    · exact quiet_allowed (hc i k) ha
    · exact (h.bed.first i k).mono fun e => quiet_zero _ _ (first_iff.mp e t ht ha)

lemma solo (hc : Corners s w ⟨n, true⟩) (he : Ev (w.Ends ⟨n, true⟩)) :
    Ev (World.Solo s.v w) := by
  have all : Ev (∀ i k t, Quiet (s.v.hub i 0) (w.coil i k) t) := by
    refine Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun k => ?_
    have below : Ev (∀ t, t.tick ≤ ⟨n, true⟩ → Quiet (s.v.hub i s.b) (w.coil i k) t) :=
      ev_tones_le fun _ ht => h.quiet ht.1 (hc.mono ht) i k
    evt [below, he] with g ends
    intro t
    by_cases ht : t.tick ≤ ⟨n, true⟩
    · have q := g t ht
      have zone (f : Face) : f.zone (s.v.hub i 0) = f.zone (s.v.hub i s.b) := by cases f <;> rfl
      refine ⟨?_, ?_, q.chi⟩
      · intro f
        rw [zone]
        exact q.amp f
      · intro f
        rw [zone]
        exact q.sing f
    exact quiet_zero _ _ fun _ => World.coil_zero (ends _ ht) _ _ _
  evt [all, h.sparse, h.still] with q sp st
  exact ⟨st, sp, fun i k f l t => (q i k t).amp f l, fun i k f l t => (q i k t).sing f l,
    fun i k B t => (q i k t).chi B⟩

end ProbeRun

lemma allowed_one (ht : t.tick = ⟨1, true⟩) : Allowed t := by
  have adm : Tone.Admits 1 t.k := (show t.n = 1 from congrArg Tick.n ht) ▸ t.admits
  refine ⟨congrArg Tick.δ ht, ?_⟩
  unfold Tone.Admits at adm
  rw [abs_eq_max_neg]
  omega

lemma rest_drop (H : Hub) (ht : ¬(t.δ = false ∧ t.k = 0)) : Zeros (Coil.rest H) t := by
  have ne : t ≠ 0 := by rintro rfl; exact ht ⟨rfl, rfl⟩
  rintro (l | ⟨f, l⟩)
  · simp [Coil.rest, Face.const, ne]
  · cases f <;> cases l <;> simp [Coil.rest, Face.const, Coil.innerChi0, ne, ht]

lemma test_pin (h : s.Testing) : s.pin = false := by simp [Track.pin, h.insert]

end Floor

-- end internal

/-- Initiate a linear probe. -/
public theorem Track.Testing.start {c : Source.Config} [c.Ready] {j : Job c}
    {s : Track j} (hf : s.Testing) :
    ∃ w : ℋ (World j), s.Healthy w ∧ s.Opening w ∧
      (∀ t ≤ s.e, s.Runs w t) ∧ Ev (w.Ends s.e) ∧
      Ev (World.Solo s.v w) ∧ s.Rest w 1 := /-impl-/ by
  obtain ⟨φ, clear, beat⟩ := hf.toScene.base_phase s.K
  obtain ⟨w, h, -⟩ := program hf.toFits (hf.untargeted (test_pin hf)) ⟨clear, beat⟩
  have ready : ProbeRun s w 1 := by
    refine ⟨h.toSetup, hf, h.quiet.mono fun g t dis =>
      g t (fun e => dis (allowed_one (e.trans hf.insert))), ?_, ?_⟩
    · intro i k l t ht
      have lt := ht.trans_lt (show _ < s.e by rw [hf.insert]; decide)
      exact (h.page_coef (h.lower _ lt) i k l).mono eqOn_of_eq
    · intro i k
      have below : Ev (∀ t : Tone, t.tick < s.e →
          ∀ l, coef t (w.coil i k l) = coef t (rest s.v s.b i l)) := by
        exact ev_tones_lt fun _ ht => Ev.forall_finite.mpr (h.page_coef (h.lower _ ht) i k)
      evt [h.ends, below] with he g
      refine first_iff.mpr fun t ht dis l => ?_
      by_cases le : t.tick ≤ s.e
      · rw [g t (lt_of_le_of_ne le (fun e => dis (allowed_one (e.trans hf.insert))))]
        exact rest_drop _ (by simp [ht]) l
      exact World.coil_zero (he _ le) _ _ _
  have solo := ready.solo
  rw [← hf.insert] at solo
  exact ⟨w, h.healthy, h.opening, h.runs, h.ends,
    solo ((h.runs s.e le_rfl).works) h.ends, ready.bed⟩

-- begin internal

namespace Floor

/-! ### Automatic equations at forbidden harmonics

For a new tick it is enough to solve in the corners and, for
allowed harmonics only, the exterior wave equation, incidence
and sync. At forbidden tones:

* Wave: quiet through lower ticks for primal; for variation,
  use support. The support for the polynomial exterior panel
  calculation consists of the allowed tones and the primal
  means. It is closed under multiplication (a product of two
  variations is zero). Hence, once we see jet inputs vanish
  outside this support, so does the resulting wave polynomial.
* Incidence: both exterior amplitude and lead vanish.
* Sync: exterior and corner quietness on both sides.

See `ProbeRun.advance`.
-/

def probeSupport : Set Tone := {t | |t.k| = (t.δ.toNat : ℤ)}

lemma probeSupport_ok : Panel.Allowed probeSupport := by
  refine ⟨rfl, ?_⟩
  intro a b t mix ha hb
  simp only [probeSupport, mem_ofPred, abs_eq_max_neg] at ha hb ⊢
  have d := mix.d
  have k := mix.k
  have one : t.δ.toNat ≤ 1 := by cases t.δ <;> decide
  omega

lemma jet_zero {w : World j} (sp : Sparse w) (hs : Still w)
    (ht : t ∉ probeSupport) (x : Pt) :
    w.extPanel.jet x t = 0 := by
  have mute : Panel.Match x (w.extPanel.a t) 0 :=
    .eq (sp t (fun ha => ht (by simp [probeSupport, ha.1, ha.2])))
  cases h : t.δ
  · exact Panel.jet_silence (fun e => ht (by simp [probeSupport, h, e])) mute
  · obtain ⟨g, i, p⟩ := hs t.tick (fun e => by
      have : t.δ = false := congrArg Tick.δ e
      simp [h] at this)
    exact World.jet_var_zero h x (.eq (congrArg Chord.metric g)) (congrFun i x) (.eq p) mute

lemma disallowed_left (hz : z.δ = false) (le : t.tick ≤ z) : ¬ Allowed t := by
  intro a
  have bad : true ≤ false := calc
    true = t.δ := a.1.symm
    _ ≤ z.δ := le.2
    _ = false := hz
  exact (by decide : ¬ true ≤ false) bad

lemma disallowed_even (he : Even t.n) : ¬ Allowed t := by
  obtain ⟨n, hn⟩ := he
  have := t.admits
  unfold Tone.Admits at this
  intro a
  have hk := a.2
  rw [abs_eq_max_neg] at hk
  omega

lemma Setup.sparse_read [c.Ready] (h : Setup s w) (hs : Ev (Sparse w)) (z : Tick) :
    Ev (World.Reads s.r w z) :=
  h.read (hs.mono fun sp t _ _ e =>
    sp t (e.elim (fun p => disallowed_left p (le_refl t.tick))
      disallowed_even))

namespace ProbeRun
variable (h : ProbeRun s w n)
include h

lemma quiet_wave [c.Ready] (ha : ¬ Allowed t) : Ev (World.Wave s.v w t) := by
  cases d : t.δ
  · exact h.calm_wave (h.sparse.mono fun sp i hi => sp i (disallowed_left d hi.le))
      (fun _ => h.sparse.mono fun sp => sp t ha)
  · evt [h.sparse, h.still, h.healthy.shape] with sp hs sh
    exact (sh.wave t).mpr fun x _ =>
      probeSupport_ok.wave (fun _ _ bad => jet_zero sp hs bad x)
        (fun bad => ha ⟨d, by simpa [probeSupport, d] using bad⟩)

lemma quiet_incident [c.Ready] (ha : ¬ Allowed t) : World.Incident s.v s.K s.e s.u w t :=
  World.incident_zero (h.sparse.mono fun sp => sp t ha)
    (h.healthy.lead_quiet h.fit.ground
      (fun e => ha (allowed_one (e.trans h.test.insert)))
      (fun _ _ ne => h.still.mono fun g => (g _ ne).1))

lemma quiet_sync (ha : ¬ Allowed t) (hn : t.n ≤ n) (ne : t ≠ 0)
    (hc : Corners s w t.tick) :
    Ev (World.Sync s.v w t) := by
  have all : Ev (∀ i k, Quiet (s.v.hub i s.b) (w.coil i k) t) :=
    Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr (h.quiet hn hc i)
  have yes : World.Sync s.v 0 t := World.sync_zero rfl ne
  evt [h.sparse, h.still, all] with sp hs q
  refine ⟨yes.1.transfer (sp t ha) ?_, yes.2.transfer (hs _ (mt Tone.tick_eq_zero.mp ne)).2.2 ?_⟩
  · exact fun i k l x hx => ((q i k).amp .outer l ha x hx).symm
  · exact fun i k B x hx => ((q i k).chi B ne x hx).symm

lemma advance [c.Ready] (ne : z ≠ 0) (le : z.n ≤ n) (hc : Corners s w z)
    (sing : ∀ t : Tone, t.tick = z → Allowed t →
      Ev (World.Wave s.v w t) ∧ World.Incident s.v s.K s.e s.u w t ∧ Ev (World.Sync s.v w t)) :
    s.Runs w z := by
  have each (t : Tone) (ht : t.tick = z) :
      Ev (World.Wave s.v w t) ∧ World.Incident s.v s.K s.e s.u w t ∧ Ev (World.Sync s.v w t) := by
    subst z
    by_cases ha : Allowed t
    · exact sing t rfl ha
    exact ⟨h.quiet_wave ha, h.quiet_incident ha,
      h.quiet_sync ha le (by rintro rfl; exact ne rfl) hc⟩
  exact ⟨h.sparse_read h.sparse z, h.dug z, fun t _ => h.eik t,
    fun t ht => (each t ht).1, fun t ht => (each t ht).2.1, fun t ht => (each t ht).2.2, hc⟩

end ProbeRun

/-! ## Filling another order

* `FullPass.split`: put a resting page at the new primal tick,
  yielding `SplitPass` (primal filled, variation still blank). No
  allowed harmonics there and corner equations from rest.
* Variation tick if even: take blank. Again no allowed harmonics.
  Corner result `probe_even` gives the equations for the probe
  projection, which is the world itself (we were careful to maintain
  the fixed-point condition).
* Variation tick if odd: there are allowed harmonics, but the
  general odd step can help (the quiet primals give its
  `CanFinish` precondition). Need to project away any newly
  populated forbidden harmonics without disturbing the allowed
  ones; develop some tools first.
-/

/-- Endpoint ready for publication. -/
structure FullPass (s : Track j) (w : ℋ (World j)) (n : ℕ) : Prop
    extends ProbeRun s w n where
  runs : ∀ z ≤ ⟨n, true⟩, s.Runs w z
  ends : Ev (w.Ends ⟨n, true⟩)

/-- New primal tick filled but its companion still blank. -/
structure SplitPass (s : Track j) (w : ℋ (World j)) (n : ℕ) : Prop
    extends ProbeRun s w n where
  runs : ∀ z < ⟨n, true⟩, s.Runs w z
  ends : Ev (w.Ends ⟨n, true⟩)
  blank : Ev (w ⟨n, true⟩ = 0)

lemma ProbeRun.pedals [c.Ready] (h : ProbeRun s w n) : Corners s w ⟨n, false⟩ := by
  intro i k
  have hub := h.fit.hub i
  refine Coil.Works.congr ?_ hub (fun l t ht => strand_symm (h.bed.primal i k l t ht))
  exact (Coil.rest_spec hub _).mono (subset_univ _) (subset_univ _)

lemma primal_lt : (⟨n, false⟩ : Tick) < ⟨n, true⟩ :=
  lt_of_le_of_ne ⟨le_rfl, (by decide : false ≤ true)⟩
    (fun e => Bool.false_ne_true (congrArg Tick.δ e))

lemma prior (lt : z < ⟨n+1, true⟩) (off : z ≠ ⟨n+1, false⟩) :
    z ≤ ⟨n, true⟩ := by
  refine ⟨Nat.le_of_lt_succ (lt_of_le_of_ne lt.le.1 (fun e => ?_)), lt.le.2⟩
  cases b : z.δ
  · exact off (Tick.ext e b)
  · exact lt.ne (Tick.ext e b)

/-- Put down a resting corner page, extending the primal bed. -/
lemma ProbeRun.pedal [c.Ready] (h : ProbeRun s w n) :
    ∃ d : ℋ (World j), ProbeRun s d (n+1) ∧ Ev (∀ z ≠ ⟨n+1, false⟩, w z = d z) := by
  let a : Tick := ⟨n+1, false⟩
  let d : ℋ (World j) := fun [Cur] z =>
    ((w z).chord, (w z).ink, (w z).phase, (w z).notes,
      if z = a then page (rest s.v s.b) z else (w z).fork)
  have eq : Ev (∀ z ≠ a, d z = w z) := Ev.all fun z off => by
    dsimp [d]
    rw [ite_eq_right off]
    rfl
  have fill : Ev ((d a).fork = page (rest s.v s.b) a) := Ev.all (ite_eq_left rfl)
  have new : Setup s d := by
    have ne : a ≠ 0 := fun e => (n.succ_ne_zero (congrArg Tick.n e))
    refine ⟨h.fit, h.null, h.healthy.change ne eq ?_, h.still⟩
    have old := h.healthy.safe a
    refine ⟨old.chord, old.ink, old.phase, old.notes, ?_⟩
    evt [fill] with fill
    rw [fill, show (s.pin && a.δ) = false by exact Bool.and_false _]
    exact fun _ _ => rfl
  refine ⟨d, ⟨new, h.test, h.sparse, ?_, ?_⟩, eq.mono fun e _ ne => (e _ ne).symm⟩
  · intro i k l t ht
    rcases eq_or_ne t.tick a with e | ne
    · exact (new.page_coef (e ▸ fill) i k l).mono eqOn_of_eq
    · exact strand_trans (World.coil_agrees (eq.mono fun g => g _ ne) _ _ _ _)
        (h.bed.primal i k l t ⟨(prior (ht.trans_lt primal_lt) ne).1, ht.2⟩)
  · intro i k
    evt [h.bed.first i k, eq] with hw eq
    refine first_iff.mpr fun t ht ha l => ?_
    have off : t.tick ≠ a := fun e =>
      Bool.false_ne_true.symm (ht.symm.trans (congrArg Tick.δ e))
    rw [World.coil_congr (eq _ off)]
    exact first_iff.mp hw t ht ha l

lemma FullPass.split [c.Ready] (h : FullPass s w n) :
    ∃ d : ℋ (World j), SplitPass s d (n+1) ∧ Ev (∀ z ≠ ⟨n+1, false⟩, w z = d z) := by
  have step : (⟨n, true⟩ : Tick) < ⟨n+1, true⟩ :=
    lt_of_le_of_ne ⟨n.le_succ, le_rfl⟩ (fun e => n.lt_succ_self.ne (congrArg Tick.n e))
  obtain ⟨d, p, eq⟩ := h.pedal
  refine ⟨d, ⟨p, ?_, ?_, ?_⟩, eq⟩
  · intro z lt
    rcases eq_or_ne z ⟨n+1, false⟩ with rfl | off
    · refine p.advance (fun e => n.succ_ne_zero (congrArg Tick.n e)) le_rfl p.pedals ?_
      exact fun t e ha => False.elim (disallowed_left (by rw [e]) le_rfl ha)
    · have old := prior lt off
      refine h.fit.runs h.healthy p.healthy (h.runs z old) ?_
      intro y hy
      exact eq.mono fun g => g y fun e => n.lt_succ_self.not_ge ((e ▸ hy.trans old).1)
  · evt [h.ends, eq] with ends eq
    exact fun y out => (eq y (fun e => out (e.trans_le primal_lt.le))).symm.trans
      (ends _ fun le => out (le.trans step.le))
  · evt [h.ends, eq] with ends eq
    exact (eq _ primal_lt.ne').symm.trans (ends _ step.not_ge)

lemma companion_ne (n : ℕ) : (⟨n, true⟩ : Tick) ≠ 0 :=
  fun e => Bool.false_ne_true.symm (congrArg Tick.δ e)

lemma full (p : ProbeRun s w n) (runs : ∀ z < ⟨n, true⟩, s.Runs w z)
    (ends : Ev (w.Ends ⟨n, true⟩)) (last : s.Runs w ⟨n, true⟩) : FullPass s w n :=
  ⟨p, fun z le => le.lt_or_eq.elim (runs z) fun e => e ▸ last, ends⟩

lemma play_eq {h : Hub} {q r : ℋ Coil} (good : h.Good) (hq : Coil.Works h K q z) (e : Ev (q = r)) :
    Coil.Works h K r z :=
  hq.congr good fun _ _ _ => e.mono fun g => eqOn_of_eq (by dsimp; rw [g])

lemma SplitPass.even [c.Ready] (h : SplitPass s w n) (hn : Even n) : FullPass s w n := by
  have plays : Corners s w ⟨n, true⟩ := by
    intro i k
    have before : Coil.Before (s.v.hub i s.b) s.K (w.coil i k) ⟨n, true⟩ :=
      Coil.spec_of_works fun z lt => (h.runs z lt).works i k
    exact play_eq (h.fit.hub i) (before.probe_even (h.fit.hub i) (h.bed.primal i k) hn)
      (h.bed.first i k)
  refine full h.toProbeRun h.runs h.ends (h.advance (companion_ne n) le_rfl plays ?_)
  intro t ht ha
  exact False.elim (disallowed_even (t := t) (by rw [← t.tick_n, ht]; exact hn) ha)

lemma ProbeRun.ready (h : ProbeRun s w n) (i : j.Id) (k : ℋ ℤ) :
    Coil.CanFinish (s.v.hub i s.b) (w.coil i k) ⟨n, true⟩ := by
  right
  intro t lt ht l
  have quiet := quiet_rest (fun r => h.bed.primal i k r t ⟨lt.le.1, ht.le⟩)
  exact quiet.mono fun q => q.amp .inner l (disallowed_left ht le_rfl)

/-! ### Scalar masks for first-harmonic projection and rotation

A mask multiplies exterior amplitudes and corner coefficients
(leaves means untouched). In particular, it intertwines sync
of amplitudes by scaling both sides.

To preserve the exterior wave equation at a tone, suffice it
to have the character law for the mask on all ancestors
(we include all lower ticks): factor of a product tone equals
product of factors. Then wave scales like amplitude:
use the covariance of the input jets (`Mask.jet`) and lift
through the polynomial via a `PolyRel` (see `Mask.wave`).

Corner equations will be handled separately below for each
mask, via corresponding coil API.
-/

structure Mask where
  val : Tick → ℤ → ℂ
  mean (z : Tick) : val z 0 = 1
  opp (z : Tick) (k : ℤ) : val z (-k) = star (val z k)
  norm (z : Tick) (k : ℤ) : ‖val z k‖ ≤ 1

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F]

def twirl (a : ℂ) : F →L[ℝ] F :=
  a • ContinuousLinearMap.id ℝ F

lemma twirl_apply (a : ℂ) (x : F) : twirl a x = a • x := rfl

lemma twirl_dom {G : Gauge} {a : ℋ ℂ} (ha : Ev (‖a‖ ≤ 1)) : G.Dom (twirl (F := F) a) 1 := by
  refine Dom.of_le ?_
  evt [ha] with h
  rw [abs_one]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [twirl_apply, norm_smul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

end

namespace Mask

variable (m : Mask)

def factor (t : Tone) := m.val t.tick t.k

def act (w : World j) : World j := fun z =>
  ((w z).chord, (w z).ink, (w z).phase, fun k => m.val z k • (w z).notes k,
    fun i l f s k => m.val z k • (w z).fork i l f s k)

lemma off (w : World j) (hz : ∀ k, m.val z k = 1) : m.act w z = w z := by
  simp only [act, hz, one_smul]
  rfl

lemma zero {w : World j} (h : w z = 0) : m.act w z = 0 := by
  rw [act, h]
  change ((0, 0, 0, fun k => m.val z k • (0 : Verse),
    fun _ _ _ _ k => m.val z k • (0 : Pt → ℂ)) : Leaf j) = (0 : Leaf j)
  simp only [smul_zero]
  rfl

lemma notes {z : ℋ Tick} {a : ℋ Notes} (ha : Notes.Suitable v K pin b z a) :
    Notes.Suitable v K pin b z (fun k => m.val z k • a k) := by
  constructor
  · exact ha.mean.mono fun h => by simp only [h, smul_zero]
  · evt [ha.real] with h
    intro k
    rw [m.opp, h, star_smul]
  · exact ha.beat.mono fun h k => repeat_map (h k) (twirl _)
  · intro k
    exact fine_map (ha.fine k) (twirl (m.val z k)) (twirl_dom (Ev.all (m.norm z k)))

lemma echo {w : World j} (h : Echoing j pin (w z).fork) :
    Echoing j pin (m.act w z).fork := by
  cases pin
  · intro i n
    funext f s k
    exact congrArg (fun p => m.val z k • p f s k) (h i n)
  · intro i n hn
    funext f s k
    change m.val z k • (w z).fork i n f s k = 0
    rw [h i n hn]
    exact smul_zero _

lemma healthy (h : World.Healthy v K pin b w) : World.Healthy v K pin b (m.act w) := by
  refine ⟨fun z => ?_, ?_, ?_, h.chord, h.ink, h.fundamental⟩
  · obtain ⟨g, i, p, a, e⟩ := h.safe z
    exact ⟨g, i, p, m.notes a, e.mono (fun y => m.echo y)⟩
  · exact h.finite.mono fun g => g.subset (fun _ hz => mt (m.zero) hz)
  · exact fun z nz => h.depth z (nz.mono fun g => mt m.zero g)

section

variable (w : World j)

lemma amp (t : Tone) : (m.act w).scroll.A t = m.factor t • w.scroll.A t := rfl

lemma factor_mean (ht : t.k = 0) : m.factor t = 1 := by rw [factor, ht, m.mean]

lemma coil (i : j.Id) (n : ℤ) (l : Strand) (t : Tone) :
    coef t ((m.act w).coil i n l) = m.factor t • coef t (w.coil i n l) := by
  cases l with
  | front => rw [World.coil_front, World.coil_front]; rfl
  | bg b =>
    funext x
    by_cases h : t.k = 0
    · rw [m.factor_mean h, one_smul]
      cases b <;> simp only [World.coil_bulk, World.coil_port, ite_eq_left h] <;> rfl
    · cases b <;> simp only [Pi.smul_apply, World.coil_bulk, World.coil_port, ite_eq_right h, smul_zero]

variable {w}

lemma sync (h : World.Sync v w t) (how : m.factor t = 1 ∨ World.Solo v w) :
    World.Sync v (m.act w) t := by
  refine ⟨?_, h.2.transfer rfl ?_⟩
  · intro i n l x hx
    change m.factor t • coef t (w.scroll.amp l) x = _
    rw [h.1 i n l hx]
    simp only [Coil.labA, Coil.amp, coef_mk, m.coil, Pi.smul_apply]
    rw [smul_comm]
  · intro i n B x hx
    rw [Coil.chi, Coil.chi, m.coil, Pi.smul_apply]
    by_cases e : m.factor t = 1
    · rw [e, one_smul]
    have ne : t ≠ 0 := by rintro rfl; exact e (m.factor_mean rfl)
    have chi := (how.resolve_left e).chi i n B t ne x hx
    rw [Coil.chi] at chi
    rw [chi, smul_zero]

lemma vanishes {D : Set Pt} {i : j.Id} {n : ℤ} {l : Strand}
    (h : Vanishes D (w.coil i n l) t) : Vanishes D ((m.act w).coil i n l) t := by
  intro x hx
  rw [m.coil, Pi.smul_apply, h x hx, smul_zero]

lemma solo (h : World.Solo v w) : World.Solo v (m.act w) :=
  ⟨h.quiet, fun t ha => by rw [m.amp, h.notes t ha, smul_zero],
    fun _ _ _ _ _ ha => m.vanishes (h.amp _ _ _ _ _ ha),
    fun _ _ _ _ _ => m.vanishes (h.sing _ _ _ _ _),
    fun _ _ _ _ ne => m.vanishes (h.chi _ _ _ _ ne)⟩

end

def Needs (t a : Tone) := a = t ∨ a.tick < t.tick

lemma needs_left {a b q : Tone} (h : a.Mix b q) (hq : Needs t q) : Needs t a := by
  rcases hq with rfl | lt
  · by_cases e : b = 0
    · left
      simpa [e] using h
    · exact .inr (h.lt_left e)
  · exact .inr (h.le_left.trans_lt lt)

def CharacterAt (t : Tone) := ∀ ⦃a b q : Tone⦄, a.Mix b q → Needs t q →
  m.factor a * m.factor b = m.factor q

def poly {t : Tone} (hm : m.CharacterAt t) : PolyRel Unit (Rows ℂ) (Rows ℂ) where
  rel _ f x := ∀ q, Needs t q → coef q x = m.factor q * coef q (f ())
  zero _ _ _ := (mul_zero _).symm
  rat r q _ := by
    change coef q (C (algebraMap ℚ ℂ r)) = _ * coef q (C (algebraMap ℚ ℂ r))
    by_cases e : q = 0
    · rw [e, m.factor_mean rfl, one_mul]
    · simp [e]
  add ha hb q hq := by rw [coef_add, coef_add, ha q hq, hb q hq, mul_add]
  mul ha hb q hq := by
    rw [coef_mul, coef_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h := Tone.mem_splits.mp hp
    rw [ha _ (needs_left h hq), hb _ (needs_left h.swap hq), ← hm h hq, mul_mul_mul_comm]

lemma hot {x : Pt} {a : Verse} (ha : CAt ⊤ a x) (k : ℤ) (r : ℂ) :
    Panel.hot (r • a) k x = r • Panel.hot a k x := by
  have h (l : List (Fin 4)) : pds l (r • a) x = r • (pds l a x) :=
    pds_clm (twirl r) l (ha.lower le_top)
  have hg : grad4 (r • a) x = r • grad4 a x := funext fun i => h [i]
  have hh : hes4 (r • a) x = r • hes4 a x := funext fun i => funext fun j => h [i, j]
  funext s
  cases s <;> simp [Panel.hot, hg, hh, mul_left_comm _ r]

lemma jet {w : World j} (hw : World.Shape v pin w) {x : Pt} (hx : x ∈ v.exterior) (q : Tone) :
    (m.act w).extPanel.jet x q = m.factor q • w.extPanel.jet x q := by
  by_cases h : q.k = 0
  · rw [Panel.jet_mean _ _ h, Panel.jet_mean _ _ h, m.factor_mean h, one_smul]; rfl
  · rw [Panel.jet_hot _ _ h, Panel.jet_hot _ _ h]
    exact hot ((hw.actual hx q.tick).a q le_rfl) _ _

lemma wave (hw : World.Healthy v K pin b w)
    (hm : m.CharacterAt t) (h : Ev (World.Wave v w t)) :
    Ev (World.Wave v (m.act w) t) := by
  evt [h, hw.shape, (m.healthy hw).shape] with h hw hd
  refine (hd.wave t).mpr fun x hx => ?_
  have e : (m.act w).extPanel.wave t x = m.factor t • w.extPanel.wave t x :=
    funext fun l =>
      Pencil.wave.polyrel (m.poly hm) (fun _ => w.extPanel.pen x) ((m.act w).extPanel.pen x)
        (fun s q _ => congrFun (m.jet hw hx q) s) l t (.inl rfl)
  rw [e, (hw.wave t).mp h x hx, smul_zero]

lemma same_incident [c.Ready] (s : Track j) (scene : Scene s.v) (hm : m.factor t = 1)
    (h : World.Incident s.v s.K s.e s.u w t) :
    World.Incident s.v s.K s.e s.u (m.act w) t :=
  (incident_tracks (s := s)).mpr (tracks_congr s scene (incident_tracks.mp h)
    (Ev.all rfl) (Ev.all (by intro; rw [m.amp, hm, one_smul])))

end Mask

/-! ### Project the odd step

Mask `pick`: deletes higher harmonics at the new tick only.
Thus a character through each allowed tone (all relevant
factors equal 1).
-/

def pick (z : Tick) : Mask where
  val y k := if y ≠ z ∨ |k| ≤ 1 then 1 else 0
  mean _ := by simp
  opp _ _ := by simp
  norm _ _ := by split <;> simp

lemma pick_off (w : World j) {y : Tick} (ne : y ≠ z) : (pick z).act w y = w y :=
  Mask.off _ w fun _ => ite_eq_left (.inl ne)

lemma pick_yes (ha : Allowed t) : (pick z).factor t = 1 :=
  ite_eq_left (.inr ha.2.le)

lemma pick_no (hn : Odd n) (ht : t.tick = ⟨n, true⟩) (bad : ¬ Allowed t) :
    (pick ⟨n, true⟩).factor t = 0 := by
  refine ite_eq_right (not_or_intro (not_not.mpr ht) fun le => bad ⟨congrArg Tick.δ ht, ?_⟩)
  have e : t.n = n := congrArg Tick.n ht
  obtain ⟨b, hb⟩ := hn
  have := t.admits
  unfold Tone.Admits at this
  rw [abs_eq_max_neg] at le ⊢
  omega

lemma pick_character (ht : t.tick = z) (ha : Allowed t) : (pick z).CharacterAt t := by
  subst z
  have f {q} (h : Mask.Needs t q) : (pick t.tick).factor q = 1 := by
    rcases h with rfl | lt
    · exact pick_yes ha
    · exact ite_eq_left (.inl lt.ne)
  intro a b q h hq
  rw [f hq, f (Mask.needs_left h hq), f (Mask.needs_left h.swap hq), one_mul]

lemma idem (q : Coil) : q.probe.probe = q.probe := by
  refine funext fun l => Rows.ext fun t => ?_
  simp only [Coil.probe, coef_mk]
  split <;> rfl

lemma pick_coil {w d : World j} (hn : Odd n) (off : ∀ y ≠ ⟨n, true⟩, w y = d y)
    {i : j.Id} {k : ℤ} (first : (w.coil i k).probe = w.coil i k) :
    ((pick ⟨n, true⟩).act d).coil i k = (d.coil i k).probe := by
  refine funext fun l => Rows.ext fun t => ?_
  simp only [Coil.probe, coef_mk]
  rcases eq_or_ne t.tick ⟨n, true⟩ with ht | ht
  · have bit : t.δ = true := congrArg Tick.δ ht
    rw [Mask.coil]
    by_cases ha : Allowed t
    · rw [pick_yes ha, one_smul, ite_eq_left (.inr ha.2)]
    · rw [pick_no hn ht ha, zero_smul, ite_eq_right]
      simpa [Allowed, bit] using ha
  · rw [World.coil_congr (pick_off d ht)]
    split
    · rfl
    · rename_i h
      simp only [not_or, Bool.not_eq_false] at h
      rw [World.coil_congr (off _ ht).symm]
      exact first_iff.mp first t h.1 (fun a => h.2 a.2) l

lemma ProbeRun.bed_eq (h : ProbeRun s w n) (off : Ev (∀ y ≠ ⟨n, true⟩, w y = d y))
    (i : j.Id) (k : ℋ ℤ) : Coil.PrimalRest (s.v.hub i s.b) (d.coil i k) n := by
  intro l t ht
  have ne : t.tick ≠ ⟨n, true⟩ := by
    intro e
    rw [e] at ht
    exact (by decide : ¬ true ≤ false) ht.2
  exact strand_trans (World.coil_agrees (off.mono fun g => (g _ ne).symm) _ _ _ _)
    (h.bed.primal i k l t ht)

lemma SplitPass.odd [c.Ready] (h : SplitPass s w n) (hn : Odd n) :
    ∃ d : ℋ (World j), FullPass s d n ∧ Ev (∀ y ≠ ⟨n, true⟩, w y = d y) := by
  let z : Tick := ⟨n, true⟩
  let m := pick z
  -- Solve, then project to first harmonics.
  obtain ⟨d, hd, runs, off⟩ :=
    h.fit.odd_order (test_pin h.test) hn h.healthy h.runs h.ready h.blank
  have eq : Ev (∀ y ≠ z, w y = m.act d y) :=
    off.mono fun g y ne => (g y ne).trans (pick_off d ne).symm
  -- For corners this is precisely taking the probe projection, since the
  -- earlier world was already a fixed point and the new tick is odd.
  have coil (i : j.Id) (k : ℋ ℤ) :
      Ev ((m.act d).coil i k = (d.coil i k).probe) := by
    evt [off, h.bed.first i k] with off first
    exact pick_coil hn off first
  -- Odd parity also gives Setup's stillness at this tick; we thus recover
  -- the probe invariant.
  have p : ProbeRun s (m.act d) n := by
    refine ⟨⟨h.fit, h.null, m.healthy hd, ?_⟩, h.test, ?_, h.bed_eq eq, ?_⟩
    · have safe := hd.safe z
      evt [eq, h.still, safe.chord.odd, safe.ink.odd, safe.phase.odd] with eq hw g i p
      intro y hy
      rcases eq_or_ne y z with rfl | ne
      · exact ⟨g hn, i hn, p hn⟩
      · rw [← eq _ ne]; exact hw _ hy
    · evt [eq, h.sparse] with eq hw
      intro t bad
      rcases eq_or_ne t.tick z with ht | ne
      · rw [m.amp, show m.factor t = 0 from pick_no hn ht bad, zero_smul]
      · rw [World.A_eq, ← eq _ ne]; exact hw _ bad
    · intro i k
      evt [coil i k] with e
      rw [e, idem]
  -- Corner equations for that projection. To conclude, check Runs:
  -- locality below; mask covariance at allowed tones; forbidden automatic.
  have top := runs z le_rfl
  have plays : Corners s (m.act d) z := fun i k =>
    play_eq (h.fit.hub i) ((top.works i k).probe_spec (h.fit.hub i) (h.bed_eq off i k))
      ((coil i k).mono Eq.symm)
  refine ⟨_, full p ?_ ?_ (p.advance (companion_ne n) le_rfl plays ?_), eq⟩
  · intro y lt
    exact h.fit.runs h.healthy p.healthy (h.runs y lt)
      (fun b le => eq.mono fun g => g b (le.trans_lt lt).ne)
  · evt [eq, h.ends] with eq ends
    exact fun y out => (eq y (fun e => out e.le)).symm.trans (ends _ out)
  · intro t ht ha
    exact ⟨m.wave hd (pick_character ht ha) (top.wave t ht),
      m.same_incident s h.fit.toScene (pick_yes ha) (top.incident t ht),
      (top.sync t ht).mono fun g => m.sync g (.inl (pick_yes ha))⟩

lemma SplitPass.complete [c.Ready] (h : SplitPass s w n) :
    ∃ d : ℋ (World j), FullPass s d n ∧ Ev (∀ y ≠ ⟨n, true⟩, w y = d y) := by
  rcases Nat.even_or_odd n with e | o
  · exact ⟨w, h.even e, Ev.all fun _ _ => rfl⟩
  · exact h.odd o

end Floor

-- end internal

/-- Advance a linear probe (two ticks). -/
public theorem Track.Testing.advance {c : Source.Config} [c.Ready] {j : Job c}
    {s : Track j} {w : ℋ (World j)} (hf : s.Testing) {n : ℕ} (hn : 1 < n)
    (hw : s.Healthy w)
    (hl : ∀ t ≤ ⟨n-1, true⟩, s.Runs w t)
    (he : Ev (w.Ends ⟨n-1, true⟩))
    (hs : Ev (World.Solo s.v w))
    (ht : s.Rest w (n-1)) :
    ∃ d : ℋ (World j), s.Healthy d ∧
      (∀ t ≤ ⟨n, true⟩, s.Runs d t) ∧ Ev (d.Ends ⟨n, true⟩) ∧
      Ev (World.Solo s.v d) ∧ s.Rest d n ∧
      Ev (∀ t : Tick, t.n ≠ n → w t = d t) := /-impl-/ by
  obtain ⟨n, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have full : FullPass s w n :=
    ⟨⟨⟨hf.toFits, hf.untargeted (test_pin hf), hw, hs.mono fun g => g.quiet⟩,
      hf, hs.mono fun g => g.notes, ht⟩, hl, he⟩
  obtain ⟨d, split, eq₁⟩ := full.split
  obtain ⟨p, h, eq₂⟩ := split.complete
  refine ⟨p, h.healthy, h.runs, h.ends, h.solo (h.runs _ le_rfl).works h.ends, h.bed, ?_⟩
  evt [eq₁, eq₂] with eq₁ eq₂
  exact fun _ ne => (eq₁ _ (mt (congrArg Tick.n) ne)).trans (eq₂ _ (mt (congrArg Tick.n) ne))

-- begin internal

namespace Floor

/-! ## Phase-shift the probe

No probe induction hypothesis here: must preserve simpler
output properties `Single`. Rotate the world and also the harp
by a phase angle. It is an exact character everywhere. Corners
are taken care of by coil spin symmetry; incident estimates
rotate in tandem with the harp via `tracks_map`; wave rotates
by the mask result. `Lite`, even at hyper tones: slim and far
bounds survive by bounded linearity with unit-modulus factors;
sync via mask and Solo quietness (for phase). Finally stillness
and sparsity are preserved so macro constraints remain automatic.

We apply this with a negative quarter turn.
-/

namespace Turn
variable (θ : ℝ)

def α (k : ℤ) := Complex.exp (Complex.I * k * θ)

lemma opp (k : ℤ) : α θ (-k) = star (α θ k) := by
  simp [α, ← Complex.exp_conj]

def rot : Mask where
  val _ := α θ
  mean _ := by simp [α]
  opp _ := opp θ
  norm _ _ := by simp [α, Complex.norm_exp]

def tune (u : Harp j) : Harp j := fun i k => α θ k • u i k

lemma rot_character (t : Tone) : (rot θ).CharacterAt t := by
  intro a b q h _
  change α θ a.k * α θ b.k = α θ q.k
  simp only [← h.k, α, Int.cast_add, mul_add, add_mul, Complex.exp_add]

lemma norm (k : ℤ) : ‖α θ k‖ ≤ 1 := (rot θ).norm 0 k

lemma ok (h : Harp.OK j K b u) : Harp.OK j K b (tune θ u) where
  smooth i k := (h.smooth i k).mono fun g x hx => (g x hx).clm (twirl (α θ k))
  real i k := (h.real i k).mono fun g x hx => by
    simp only [tune, Pi.smul_apply, opp, g x hx, star_smul]
  mean i := (h.mean i).mono fun g x hx => by simp [tune, g x hx]
  support i k b le := (h.support i k b le).mono fun g x hx ne =>
    g x hx (fun e => ne (by simp [tune, e]))
  sym i k x hx := (h.sym i k x hx).clm (twirl (α θ k))

lemma tune_tip (u : Harp j) (i : j.Id) (k : ℤ) :
    v.tip (tune θ u) i k = α θ k • v.tip u i k :=
  funext fun _ => blend.smul _ _ _

lemma tune_strum (u : Harp j) (i : j.Id) (k : ℤ) :
    v.strum (tune θ u) i k = α θ k • v.strum u i k :=
  funext fun _ => blend.smul _ _ _

lemma lift (h : Hub) (B : Branch) (f : Trace) (z : ℂ) (x : Pt) :
    liftTip h B (z • f) x = z • liftTip h B f x := by
  rw [liftTip, liftTip, Pi.smul_apply, Matrix.mulVec_smul, smul_comm]

lemma lead (w : World j) (e : Tick) (u : Harp j) (t : Tone) :
    SameLead e u (tune θ u) w ((rot θ).act w) t t (twirl (α θ t.k)) := by
  intro i n x _
  rw [Job.lead, Job.lead]
  split
  · exact (blend.smul _ _ _).symm
  · exact map_zero _

lemma incident_rot [c.Ready] (s : Track j) (scene : Scene s.v)
    (h : World.Incident s.v s.K s.e s.u w t) :
    World.Incident s.v s.K s.e (tune θ s.u) ((rot θ).act w) t :=
  (incident_tracks (s := { s with u := tune θ s.u })).mpr (tracks_map s scene
    (incident_tracks.mp h) _ (Ev.all rfl) (Ev.all (lead θ w s.e s.u t)))

lemma quiet {h : Hub} {l : Strand} {i : j.Id} {k : ℋ ℤ}
    (hw : Coil.Agrees h (w.coil i k) (Coil.rest h) l t) :
    Coil.Agrees h (((rot θ).act w).coil i k) (Coil.rest h) l t := by
  evt [hw] with hw
  intro x hx
  rw [Mask.coil, Pi.smul_apply, hw hx]
  by_cases ht : t.k = 0
  · rw [Mask.factor_mean _ ht, one_smul]
  · rw [rest_drop h (fun bad => ht bad.2), Pi.zero_apply, smul_zero]

lemma starts {h : Hub} {i : j.Id} {k : ℋ ℤ}
    (hw : Coil.Starts h (w.coil i k) e (v.tip u i)) :
    Coil.Starts h (((rot θ).act w).coil i k) e (v.tip (tune θ u) i) where
  lower _ _ lt := quiet θ (hw.lower _ _ lt)
  quiet _ ne _ e := quiet θ (hw.quiet _ ne _ e)
  wave l t ht := by
    evt [hw.wave l t ht] with H
    intro x hx
    rw [tune_tip, lift, lift, Pi.smul_apply, Pi.smul_apply, ← smul_sub, ← H x hx]
    rw [Coil.amp, Mask.coil]
    rfl

lemma opening [c.Ready] (scene : Scene v) (hu : Harp.OK j K b u)
    (h : World.Opening v K b e u w) :
    World.Opening v K b e (tune θ u) ((rot θ).act w) where
  quiet := h.quiet
  mute _ lt := (h.mute _ lt).mono fun g => by rw [Mask.amp, g, smul_zero]
  enters t ht i n := by
    evt [h.enters t ht i n] with H
    rw [Mask.amp, tune_strum]
    exact fun x hx => congrArg (α θ t.k • ·) (H hx)
  tip i := (scene.sound.voice scene.ground.deck).tip_OK (ok θ hu) i _
  starts i n := starts θ (h.starts i n)

lemma works {h : Hub} (hh : h.Good) {i : j.Id} {k : ℋ ℤ}
    (hw : Coil.Works h K (w.coil i k) z) :
    Coil.Works h K (((rot θ).act w).coil i k) z :=
  play_eq hh (hw.spin_spec hh θ) (Ev.all
    (funext fun l => Rows.ext fun t => ((rot θ).coil w i k l t).symm))

lemma lite (solo : Ev (World.Solo v w)) {t : ℋ Tone} (h : World.Lite v K b w t) :
    World.Lite v K b ((rot θ).act w) t where
  sync := by
    evt [solo, h.sync] with g a
    exact (rot θ).sync a (.inr g)
  slim i k := by
    refine (h.slim i k).mul_const (z := α θ t.k) ?_
      (fun l => Ev.all ((rot θ).coil w i k l t)) ?_
    · exact Dom.of_le (Ev.all (by intro; rw [abs_one]; exact norm _ _))
    · intro l
      apply Ev.all
      intro
      rw [Mask.coil, ← opp, ← Tone.k_opp]; rfl
  far i k l d pos x hx := by
    have g := (h.far i k l d pos x hx).map (twirl_dom (Ev.all (norm θ t.k)))
    simp only [one_mul] at g
    simp only [Mask.coil]
    exact g

lemma single [c.Ready] (scene : Scene v) (hb : b ∈ Ico 0 (j.w/8)) (hu : Harp.OK j K b u)
    (h : World.Single v K b u w) : World.Single v K b (tune θ u) ((rot θ).act w) := by
  let s : Track j := ⟨v, K, b, ⟨1, true⟩, tune θ u, Target.zero⟩
  have fit : s.Fits := ⟨scene, hb, Nat.one_pos, ok θ hu, adm_zero _ _, fun _ => Ev.all rfl,
    fun bad => False.elim (Bool.false_ne_true bad)⟩
  have solo := h.solo.mono fun g => (rot θ).solo g
  have ready : Setup s ((rot θ).act w) :=
    ⟨fit, Ev.all rfl, (rot θ).healthy h.toHealthy, solo.mono fun g => g.quiet⟩
  have light := fun t => lite θ h.solo (h.lite t)
  refine ⟨⟨ready.healthy, ?_, light, opening θ scene hu h.opening⟩, solo⟩
  intro z
  have run := h.runs z
  exact ⟨ready.sparse_read (solo.mono fun g => g.notes) z,
    ready.dug z,
    fun t _ => ready.eik t,
    fun t e => (rot θ).wave h.toHealthy (rot_character θ t) (run.wave t e),
    fun t e => incident_rot θ { s with u := u } scene (run.incident t e),
    fun t _ => (light t).sync,
    fun i k => works θ (fit.hub i) (run.works i k)⟩

end Turn

end Floor

-- end internal

/-- Turn a linear probe by minus a quarter cycle. We state this at order
one to fit the application; that assumption is not needed here. -/
public theorem World.Single.partner {c : Source.Config} [c.Ready] {j : Job c}
    {v : j.Venue} {K : Scale} {b : ℝ}
    {u : ℋ (Harp j)} {w : ℋ (World j)}
    (hg : Ground j) (hv : v.Sound) (hb : b ∈ Ico 0 (j.w/8))
    (_order : j.order = 1)
    (hu : Harp.OK j K b u) (h : Single v K b u w) :
    ∃ (u' : ℋ (Harp j)) (d : ℋ (World j)),
      Harp.OK j K b u' ∧ Single v K b u' d ∧ Ev (Pair w d) := /-impl-/ by
  let θ := -Real.pi / 2
  exact ⟨_, _, Turn.ok θ hu, Turn.single θ ⟨hg, hv⟩ hb hu h,
    Ev.all ⟨(Turn.rot θ).amp w, fun i n t _ => (Turn.rot θ).coil w i n _ t⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
