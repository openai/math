module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.World
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelReading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Blend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailReply -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Reprise -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Trench and incoming incidence, at world stages

Properties for the inductive construction of exterior coefficients,
through provisional and final stages of each tick.

The algebra here:

* A **triple**: chord of one tick, and the two readings error and cusp
  (the nonlinear functions of chords through the tick). On triples
  we need just a linear test: `InTrench` (already in both gauges).
  Similarly a sheet `Runsheet` for incident amplitudes at a tone.
* Interpolation: the nonlinear readings commute with blending,
  so we just bring the results into the disk.
* To make the triple for a new positive tick (`lay`), it suffices
  to provide a candidate passing the linear test and then verify
  the readings **assuming readability through the tick**, obtained
  from the classical part of that test.
* Provision: use trimmed regular plots for the candidate `reply`.
* Macro solution: candidate is the provisional triple plus a
  linearized correction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

noncomputable section

open scoped EvRW
open ER Veil Aug Set
open scoped Accelerate

variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
variable {w d : ℋ (World j)} {pin : Bool} {b : ℝ} {e z : Tick} {u : ℋ (Harp j)}

/-! ## Triples and sheets -/

namespace World

-- begin internal

open Tail

abbrev Triple (c : Source.Config) :=
  Chord c × (ℝ → Source.Slots c) × TenF

def triple (w : World j) (z : Tick) : Triple c :=
  (w.scroll.chord z, w.scroll.error j z, w.scroll.cusp j z)

theorem triple_eq {w : World j} {p : Triple c}
    (h : w.scroll.chord z = p.1) (he : ∀ t, w.scroll.error j z t = p.2.1 t)
    (hc : ∀ x, w.scroll.cusp j z x = p.2.2 x) :
    w.triple z = p :=
  Prod.ext h (Prod.ext (funext he) (funext hc))

abbrev WarmTail (j : Job c) (K : Scale) :=
  Both K (fun G I => WSmooth G j.D I 1 (order c) (E := Ten ℝ))

/-- The linear test we need at a tick. -/
structure InTrench (j : Job c) (K : Scale) (p : ℋ (Triple c)) : Prop where
  tame : Both K (Chord.Tame j) p.1
  clean : Ev (p.2.1 = 0)
  tail : WarmTail j K (p.1.metric - p.2.2)

derive_ev InTrench

theorem dug_iff : Dug K w z ↔ InTrench j K (w.triple z) := by
  constructor
  · intro h
    exact ⟨⟨h.now.tame, h.classic.mono fun e l => (e l).tame⟩,
      h.now.error.mono fun e => funext fun _ => e trivial,
      ⟨h.now.tail, h.classic.mono fun e l => (e l).tail⟩⟩
  · rintro ⟨ht, he, hf⟩
    refine ⟨⟨ht.now, he.mono fun e _ _ => congrFun e _, hf.now⟩, ?_⟩
    evt [ht.classic, hf.classic, he]
    exact fun l => ⟨ht.classic l, Ev.all fun _ => congrFun he _, hf.classic l⟩

theorem warmDisk : Disk K.g (WarmTail j K) :=
  Both.disk ⟨WSmooth.zero, fun hx hy ha => hx.add (hy.smul ha)⟩

theorem trenchDisk : Disk K.g (InTrench j K) where
  zero := by
    refine ⟨(Both.disk Chord.Tame.disk).zero, Ev.all rfl, ?_⟩
    change WarmTail j K (0 - 0)
    simp only [sub_zero]
    exact warmDisk.zero
  step {p q a} hp hq ha := by
    refine ⟨(Both.disk Chord.Tame.disk).step hp.tame hq.tame ha, ?_, ?_⟩
    · evt [hp.clean, hq.clean]
      change p.2.1 + a • q.2.1 = 0
      rw [hp.clean, hq.clean, smul_zero, add_zero]
    · change WarmTail j K (p.1.metric + a • q.1.metric - (p.2.2 + a • q.2.2))
      simp only [add_sub_add_comm, ← smul_sub]
      exact warmDisk.step hp.tail hq.tail ha

theorem InTrench.digs {p : ℋ (Triple c)} (h : InTrench j K p)
    (he : Ev (w.triple z = p)) : Dug K w z := by
  rw [dug_iff]
  evrw [he]
  exact h

section
variable {a : Tone} {G : Gauge} {I : Set ℝ}

/-- The two fields to estimate (amplitude and residual), for each label and echo. -/
abbrev Runsheet (j : Job c) :=
  j.Id → ℤ → (Pt → Ten ℂ) × (Pt → Ten ℂ)

def sheet (e : Tick) (a : Tone) (w : World j) (u : Harp j) : Runsheet j :=
  fun i n => (w.scroll.A a ∘ j.echo n,
    w.scroll.A a ∘ j.echo n - j.lead e u w.scroll.toLogbook a i n)

def IncomingSheet (v : j.Venue) (G : Gauge) (I : Set ℝ) (x : ℋ (Runsheet j)) : Prop :=
  ∀ (i : j.Id) (n : ℋ ℤ),
    v.RigBd G I i n (4*j.w) j.m ((x i n).1 ∘ v.fly i) ∧
    v.RigBd G I i n (4*j.w) (j.m + Job.Venue.bonus c) ((x i n).2 ∘ v.fly i)

derive_ev IncomingSheet

theorem sheetDisk : Disk K.g (Both K (IncomingSheet v)) := by
  apply Both.disk
  exact ⟨fun _ _ => ⟨fun _ _ => symDisk.zero, fun _ _ => symDisk.zero⟩,
    fun hx hy ha i n => ⟨
      fun z hz => symDisk.step ((hx i n).1 z hz) ((hy i n).1 z hz) ha,
      fun z hz => symDisk.step ((hx i n).2 z hz) ((hy i n).2 z hz) ha⟩⟩

theorem sheet_iff : IncomingSheet v G I (w.sheet e a u) ↔
    v.IncAmp G I e u w.scroll.toLogbook a (w.scroll.A a) :=
  ⟨fun h => ⟨fun i n => (h i n).1, fun i n => (h i n).2⟩,
    fun h i n => ⟨h.all i n, h.error i n⟩⟩

theorem incident_iff : Incident v K e u w a ↔ Both K (IncomingSheet v) (w.sheet e a u) :=
  ⟨fun h => ⟨sheet_iff.mpr h.now, h.classic.mono fun hh l => sheet_iff.mpr (hh l)⟩,
    fun h => ⟨sheet_iff.mp h.now, h.classic.mono fun hh l => sheet_iff.mp (hh l)⟩⟩

end

-- end internal

/-! ## Locality -/

public theorem Dug.congr (h : Dug K w z)
    (he : ∀ t ≤ z, Ev ((d t).chord = (w t).chord)) : Dug K d z := /-impl-/ by
  have ha : Ev (∀ t ≤ z, d.scroll.chord t = w.scroll.chord t) := ev_le he
  refine (dug_iff.mp h).digs ?_
  evt [ha]
  unfold triple Logbook.error Logbook.cusp
  rw [ha _ le_rfl, Logbook.under_congr ha]

public theorem Incident.congr {a : Tone} (h : Incident v K e u w a)
    (he : 0 < e.n) (hd : ∀ t < a.tick, Ev ((d t).chord = (w t).chord))
    (ha : Ev (d.scroll.A a = w.scroll.A a)) :
    Incident v K e u d a := /-impl-/ by
  have heq : Ev (d.sheet e a u = w.sheet e a u) := by
    have eq : Ev (∀ t < a.tick, d.scroll.chord t = w.scroll.chord t) := ev_lt hd
    evt [eq, ha]
    unfold sheet
    rw [ha, Job.lead_congruence he eq]
  rw [incident_iff] at h ⊢
  evrw [heq]
  exact h

end World

/-! ## Initialization -/

variable [c.Ready]
open World

public theorem Ground.chord (hg : Ground j) (K : Scale) :
    Chord.Apt j K j.chord ∧ j.chord.Periodic j := /-impl-/
  ⟨Chord.apt hg ⟨hg.chord_tame, Ev.all fun _ => hg.chord_tame⟩, hg.station_periodic⟩

/-- The trench property is automatic if we start with the station and
all the other chords are silent. -/
public theorem Ground.dug_quiet (hg : Ground j)
    (hb : Ev ((w 0).chord = j.chord))
    (hq : ∀ t ≤ z, t ≠ 0 → Ev ((w t).chord = 0)) :
    World.Dug K w z := /-impl-/ by
  have hc := (hg.chord K).1.tame
  have hq' : Ev (∀ t ≤ z, t ≠ 0 → w.scroll.chord t = 0) := ev_quiet hq
  change Ev (w.scroll.chord 0 = _) at hb
  have hr : Ev (w.scroll.Readable j z) := by
    evt [hb, hq']
    refine hg.readable hb fun t ht _ => ?_
    by_cases e : t = 0
    · rw [e, hb]
      exact hg.chord_tame
    · rw [hq' _ ht e]
      exact Chord.Tame.disk.zero
  by_cases e : z = 0
  · have h : InTrench j K (j.chord, 0, j.chord.cusp j) :=
      ⟨hc, Ev.all rfl, ⟨hg.chord_tail, Ev.all fun _ => hg.chord_tail⟩⟩
    refine h.digs ?_
    evt [hb, hr, hq']
    refine triple_eq (e.symm ▸ hb) (fun t => ?_) (fun x => ?_)
    · rw [(hr.error t).quiet hq', ite_eq_left e, hb, hg.key_error]; rfl
    · rw [(hr.cusp x).quiet hq', ite_eq_left e, hb, hg.stamp_cusp]
  refine trenchDisk.zero.digs ?_
  evt [hr, hq']
  exact triple_eq (hq' z le_rfl e) (fun t => ((hr.error t).quiet hq').trans (ite_eq_right e))
    (fun x => ((hr.cusp x).quiet hq').trans (ite_eq_right e))

namespace World.Healthy
variable (hw : Healthy v K pin b w) (hg : Ground j)
include hw hg

-- begin internal

theorem readable (z) : Ev (w.scroll.Readable j z) :=
  (hw.score hg).card.mono fun h => h.readable z

-- end internal

public theorem dug_odd (hz : Odd z.n) : Dug K w z := /-impl-/ by
  refine trenchDisk.zero.digs ?_
  evt [hw.readable hg z, hw.chord_odd] with hr ho
  have h (t) (_ : t ≤ z) : Odd t.n → w.scroll.chord t = 0 := ho t
  exact triple_eq (ho z hz) (fun t => (hr.error t).odd hz h) (fun x => (hr.cusp x).odd hz h)

public theorem dug_var (hz : z.δ = true)
    (hq : ∀ t ≤ z, t.δ = true → Ev ((w t).chord = 0)) :
    Dug K w z := /-impl-/ by
  refine trenchDisk.zero.digs ?_
  have h : Ev (∀ t ≤ z, t.δ = true → w.scroll.chord t = 0) := ev_quiet hq
  evt [hw.readable hg z, h] with hr h
  exact triple_eq (h z le_rfl hz) (fun t => (hr.error t).var hz h) (fun x => (hr.cusp x).var hz h)

public theorem lead_var (he : e.δ = false) {a : Tone} (hz : a.δ = true)
    (hq : ∀ t ≤ a.tick, t.δ = true → Ev ((w t).chord = 0)) :
    Ev (j.lead e u w.scroll.toLogbook a = 0) := /-impl-/ by
  have h : Ev (∀ t ≤ a.tick, t.δ = true → w.scroll.chord t = 0) := ev_quiet hq
  exact (h.and (hw.readable hg a.tick)).mono fun p =>
    Job.lead_no_var hz he p.2 p.1 _

public theorem lead_quiet {a : Tone} (ha : a.tick ≠ e)
    (hq : ∀ t ≤ a.tick, t ≠ 0 → Ev ((w t).chord = 0)) :
    Ev (j.lead e u w.scroll.toLogbook a = 0) := /-impl-/ by
  have h : Ev (∀ t ≤ a.tick, t ≠ 0 → w.scroll.chord t = 0) := ev_quiet hq
  exact (h.and (hw.readable hg a.tick)).mono fun p =>
    Job.lead_null ha p.2 p.1 _

end World.Healthy

/-! ## Interpolation -/

namespace World

-- begin internal

section
variable {ι : Type} [Fintype ι]

section
omit [c.Ready]
variable {B : Blend ι} {w : World j} {d : ι → World j}
    (hz : z ≤ B.cap) (hb : ∀ t ≤ z, B.Rel t (fun i => d i t) (w t))

include hb

theorem chord_rel (t) (ht : t ≤ z) :
    B.Rel t (fun i => (d i).scroll.chord t) (w.scroll.chord t) :=
  (hb t ht).map ⟨⟨Leaf.chord, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable (hr : w.scroll.Readable j z) (hd : ∀ i, (d i).scroll.Readable j z)
include hz hr hd

theorem triple_avg :
    B.avg (fun i => (d i).triple z) = w.triple z := by
  refine Blend.Rel.eq ((chord_rel hb z le_rfl).prodMk (Blend.Rel.prodMk ?_ ?_))
  · exact Blend.rel_pi.mpr fun t =>
      (hr.error t).blend hz (fun i => (hd i).error t) (chord_rel hb)
  · exact Blend.rel_pi.mpr fun x =>
      (hr.cusp x).blend hz (fun i => (hd i).cusp x) (chord_rel hb)

theorem sheet_avg {a : Tone} (ha : a.tick ≤ z)
    {u : Harp j} {ud} (hu : B.Rel e ud u) :
    B.avg (fun i => (d i).sheet e a (ud i)) = w.sheet e a u := by
  apply Blend.Rel.eq (t := a.tick)
  refine Blend.rel_pi.mpr fun k => Blend.rel_pi.mpr fun n => ?_
  have hl := Job.lead_rel (ha.trans hz) (hr.lower ha) (fun i => (hd i).lower ha)
    (fun t ht => chord_rel hb t (ht.trans ha)) hu k n
  let L : Leaf j →ₗ[ℝ] (Pt → Ten ℂ) :=
    ⟨⟨fun x => x.notes a.k ∘ j.echo n, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have ht := (hb a.tick ha).map L
  exact ht.prodMk (ht.sub hl)

end

theorem disk_avg {E : Type} [AddCommGroup E] [Module ℝ E] {P : (ℋ E) → Prop}
    (h : Disk K.g P) {B : ℋ (Blend ι)} (hs : ∀ i : ι, K.Bd 0 (B.wt i))
    {p : ℋ (ι → E)} (hp : ∀ i : ι, P (p i)) :
    P (B.avg p) :=
  h.sum Finset.univ fun i _ => h.smul (hp i) (Scale.Bd.zero_iff.mp (hs i))
end

-- end internal

/-- The trench and leading incidence estimates propagate through a blend. -/
public theorem blend_tail {ι : Type} [Fintype ι] (hg : Ground j)
    {cap : Tick}
    (B : ℋ (Blend ι)) (d : ℋ (ι → World j)) (ud : ℋ (ι → Harp j))
    (hw : Healthy v K pin b w) (hd : ∀ i : ι, Healthy v K pin b (d i))
    (hb : Ev (B.cap = cap ∧
      (∀ t ≤ cap, B.Rel t (fun i => d i t) (w t)) ∧ B.Rel e ud u))
    (hs : ∀ i : ι, K.Bd 0 (B.wt i))
    (hg' : ∀ (i : ι), ∀ t ≤ cap, Dug K (d i) t)
    (hi : ∀ (i : ι) (a : Tone), a.tick ≤ cap → Incident v K e (ud i) (d i) a) :
    (∀ t ≤ cap, Dug K w t) ∧ (∀ a : Tone, a.tick ≤ cap → Incident v K e u w a) := /-impl-/ by
  have hr := hw.readable hg cap
  have hr' : Ev (∀ i, (d i).scroll.Readable j cap) :=
    Filter.eventually_all.mpr fun i => (hd i).readable hg cap
  constructor
  · intro z hz
    have eq : Ev (B.avg (fun i => (d i).triple z) = w.triple z) := by
      evt [hb, hr, hr']
      exact triple_avg (hz.trans hb.1.ge) (fun t ht => hb.2.1 t (ht.trans hz))
        (hr.lower hz) (fun i => (hr' i).lower hz)
    rw [dug_iff]
    evrw [← eq]
    exact disk_avg trenchDisk hs fun i => dug_iff.mp (hg' i z hz)
  · intro a ha
    have eq : Ev (B.avg (fun i => (d i).sheet e a (ud i)) = w.sheet e a u) := by
      evt [hb, hr, hr']
      exact sheet_avg hb.1.ge hb.2.1 hr hr' ha hb.2.2
    rw [incident_iff]
    evrw [← eq]
    exact disk_avg sheetDisk hs fun i => incident_iff.mp (hi i a ha)

/-! ## Single tick change -/

-- begin internal

/-- Given a candidate passing the linear test, build the trench at
a positive tick. To identify the nonlinear entries, we may assume
readability there, obtained from classical bounds. -/
theorem InTrench.lay {p : ℋ (Triple c)} (h : InTrench j K p)
    (hg : Ground j) (hw : Healthy v K pin b w) (hz : 0 < z)
    (hl : Ev (∀ t < z, d.scroll.chord t = w.scroll.chord t))
    (hi : Ev (d.scroll.chord z = p.1))
    (he : Ev (d.scroll.Readable j z → d.triple z = p)) :
    Dug K d z := by
  refine h.digs ?_
  evt [hl, hi, he, hw.readable hg z, h.tame.classic] with hl hi he hr hc
  refine he ⟨hr.acoustic, fun t => by rw [hl _ hz]; exact hr.ready t, fun t htz => ?_⟩
  rcases htz.lt_or_eq with ht | rfl
  · rw [hl t ht]
    exact hr.clear t htz
  · rw [hi]
    exact Chord.Resounds.clear hc hg

-- end internal

/-- Given the trench strictly below the tick, provision a suitable new
chord preserving the trench. -/
public theorem Healthy.provision (hw : Healthy v K pin b w) (hg : Ground j)
    (hz : 0 < z)
    (hl : ∀ t < z, Dug K w t) :
    ∃ g : ℋ (Chord c), Chord.Suitable j K pin z g ∧ Ev (g.profile = 0) ∧
      ∀ d : ℋ (World j), (∀ t < z, Ev ((d t).chord = (w t).chord)) →
        Ev ((d z).chord = g) → Dug K d z := /-impl-/ by
  -- Blank the tick so the profile is zero there; preserve health.
  let u : ℋ (World j) := Function.update w z 0
  have hz' : Ev (u z = 0) := Ev.all (Function.update_self ..)
  have hu : Healthy v K pin b u := by
    refine hw.change hz.ne' (Ev.all fun _ ht => Function.update_of_ne ht ..) ?_
    evrw [hz']; exact Leaf.Safe.disk.zero
  have hs := hu.score hg
  have suit := hs.suitable hu.tempo z
  refine ⟨_, suit, Ev.all rfl, fun d he hd => ?_⟩

  -- Candidate triple passes the linear test: removing the cusp
  -- leaves a regular field.
  have p : InTrench j K (u.scroll.reply j z, 0, u.scroll.peak j z) := by
    refine ⟨suit.tame, Ev.all rfl, ?_⟩
    change WarmTail j K (u.scroll.hall j z + u.scroll.peak j z - u.scroll.peak j z)
    simp only [add_sub_cancel_right]
    exact ⟨hs.hall z, hs.card.mono fun hc _ => (hc.score _).hall z⟩

  -- Through lower ticks the errors still vanish.
  have hue (t) (ht : t < z) : Ev ((u t).chord = (w t).chord) :=
    Ev.all (congrArg Leaf.chord (Function.update_of_ne ht.ne ..))
  have hl' : Ev (∀ t < z, u.scroll.error j t = 0) :=
    ev_lt fun t ht => (dug_iff.mp ((hl t ht).congr (fun i hi => hue i (hi.trans_lt ht)))).clean

  -- Identify new nonlinear entries by the high plot.
  have he' : Ev (∀ t < z, d.scroll.chord t = u.scroll.chord t) :=
    ev_lt fun t ht => ((he t ht).and (hue t ht)).mono fun h => h.1.trans h.2.symm
  refine p.lay hg hu hz he' hd ?_
  evt [he', hl', hz', hd, hs.card] with he hl h0 hd hc
  intro rd
  have hp := congrArg (fun x => x.chord.profile) h0
  obtain ⟨a, c⟩ := hc.read_reply rd (hc.record_reply hz hp hl he hd)
  exact Prod.ext hd (Prod.ext a c)

end World

/-! ### Macro step correction -/

namespace Restoration
variable {late : Bool} {f : ℋ TenF} {μ : ℋ Source.Profile} {x : ℋ (Run c ℝ)}
variable (hr : Restoration j K late f μ x)
include hr

public theorem smooth (hg : Ground j) :
    Ev (COn ⊤ x.g (j.base.phi '' j.arena) ∧ COn ⊤ x.slots univ) := /-impl-/
  hr.clear.classic.mono fun h => Reprise.smooth hg h

-- begin internal

open Reprise

omit [c.Ready] in
theorem live (hg : Ground j) : Ev (Live j (0, μ, f) x) := by
  evt [hr.lin, hr.profile]
  exact ⟨hg, rfl, hr.profile.1, hr.lin⟩

-- end internal

public theorem chord (hg : Ground j) :
    Chord.Apt j K (j.base.linPull x, x.slots, μ) ∧
    Ev (Chord.Beat j late (j.base.linPull x, x.slots, μ)) := /-impl-/ by
  refine ⟨Chord.apt hg ?_, ?_⟩
  · refine ⟨tame hg (.inl rfl) hr.clear.now (hr.profile.mono fun h => h.2) hr.sym, ?_⟩
    evt [hr.clear.classic, hr.profile]
    exact fun l => tame hg (.inr ⟨l, rfl⟩) (hr.clear.classic l)
      (Ev.all fun hx => hr.profile.2 hx) (hr.profile.1.profile_sym _)
  · have l := hr.live hg
    cases late
    · evt [hr.metric, hr.slots, l]
      exact l.periodic hr.metric hr.slots
    · have e := hr.fixed rfl
      evt [hr.metric, hr.slots, l, e]
      exact l.late hr.metric hr.slots e

/-- A linearized correction preserves the trench at the tick. -/
public theorem dug (hg : Ground j) (hw : World.Healthy v K pin b w)
    (hz : 0 < z) (h : World.Dug K w z)
    (hl : ∀ t < z, Ev ((d t).chord = (w t).chord))
    (he : Ev ((d z).chord = (w z).chord + (j.base.linPull x, x.slots, μ))) :
    World.Dug K d z := /-impl-/ by
  have changeTriple : InTrench j K (Reprise.insert j (0, μ, f) x, 0, roll j (0, μ, f) x) := by
    refine ⟨(hr.chord hg).1.tame, Ev.all rfl, ?_⟩
    exact ⟨Reprise.tail hg (.inl rfl) hr.clear.now,
      hr.clear.classic.mono fun h l => Reprise.tail hg (.inr ⟨l, rfl⟩) (h l)⟩
  have p := trenchDisk.add (dug_iff.mp h) changeTriple
  have hl' : Ev (∀ t < z, d.scroll.chord t = w.scroll.chord t) := ev_lt hl
  refine p.lay hg hw hz hl' he ?_
  evt [hl', he, hr.live hg, hw.chord, hw.readable hg z] with hl he l s rw'
  intro rd
  obtain ⟨a, c⟩ := l.response hz rw' rd s hl he
  exact Prod.ext he (Prod.ext (a.trans (add_zero _).symm) c)

end Restoration

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
