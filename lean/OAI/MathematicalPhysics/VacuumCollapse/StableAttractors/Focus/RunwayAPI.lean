module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Studio
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Verse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.RecipeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Test -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Series

-- for evrw on coil predicates -- internal

/-!
# Node edits and fast solution in the focused recurrence

Part of [V] K. Works in a
`Session` for a new tick (see `Studio`; all lower ticks solved).
Public theorems in `Track` at the end of the file; helpers in `Reeds`.

* `run` is the interface to splice an edit function throughout all
  echoed cores. Used with `Corner` operations (`Builder`, `Shift`,
  `Resonance`) in the following.
* `set_nodes`, `rephase`: node work needed to prepare a row, and to
  react to a macro restoration.
* `complete`: generic fast solve to finish the tick. Use `fill` to
  solve exterior waves, tune incoming amplitudes on cores to match at
  incoming cuts, finish cores (inner column; outgoing adjustment), and
  `broadcast` an outgoing correction into the exterior to match at
  outgoing cuts. (`fill` and `broadcast` in `NotesAPI`.)
* `second`: special finish in the circular case (no second harmonic).
* `toggle`, `shift`: resonance adjustments in the two scenarios with
  pinned variations (carve, train). Open rows at variation order N.
  May also change lower variations back to order N−4.
* In `shift`, `inject` splices the core change, with "burst" at
  side order N−1. Next broadcast the burst itself, restoring the side
  solution; prepare the top order again. Output includes the comparison
  data for the phase controller equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

noncomputable section

open scoped EvRW

open Veil ER Set Rows
open Corner hiding Pt
open Job.Venue World

-- begin internal

namespace Reeds

variable {c : Source.Config} {j : Job c} {v : j.Venue} {s : Track j}
variable {i : j.Id} {t : Tone} {z : Tick}

/-! ## Arbitrary edits of core nodes

In the periodic case (tick is primal or not pinned) every coil literally
repeats at each echo. We enforce this automatically by calling the edit
function with echo parameter zero.

In the pinned variation case ("late"), negative echoes are quiet (variation
coefficients vanish on their zones, not just cuts). We only edit nonnegative
echoes. In particular this avoids requiring that an algorithm yield literally
zero output on an input that is zero on its zone.
-/

def late (s : Track j) (z : Tick) : Bool := s.pin && z.δ

def active (s : Track j) (z : Tick) (n : ℤ) : Prop := late s z = true → 0 ≤ n

def freeze (s : Track j) (z : Tick) (n : ℤ) : ℤ := if late s z then n else 0

lemma inactive {n} (hn : ¬active s z n) : late s z = true ∧ n < 0 := by
  unfold active at hn
  push Not at hn
  exact hn

/-- An edit of a coil changing only front fields in a set of ticks. -/
structure Clip (S : Set Tick) (p q : Coil) : Prop where
  bg (l : BG) (t : Tone) : coef t (p (.bg l)) = coef t (q (.bg l))
  off (f : Face) (l : Front) (t : Tone) (_ : t.tick ∉ S) :
    coef t (p (.front f l)) = coef t (q (.front f l))

namespace Clip
variable {S : Set Tick} {p q r : Coil}

lemma trans (h : Clip S p q) (h' : Clip S q r) : Clip S p r :=
  ⟨fun l t => (h.bg l t).trans (h'.bg l t),
    fun f l t ht => (h.off f l t ht).trans (h'.off f l t ht)⟩

lemma edit (hz : z ∈ S) {f F} : Clip S p (Coil.editFace p z f F) := by
  refine ⟨fun _ _ => (editFace_bg _).symm, ?_⟩
  intro _ _ t ht
  simp [editFace_fr, (ne_of_mem_of_not_mem hz ht).symm]

end Clip

/-- Callback for editing in each node-echo. -/
abbrev Op (j : Job c) := j.Id → ℤ → Coil → Coil

/-- Pasting an operation on coils at all active echoes. Even inadmissible
"junk" slots are unchanged, for convenience. -/
structure Splice (s : Track j) (z : Tick) (S : Set Tick) (w d : World j)
    (P : Op j) : Prop where
  off (u : Tick) (_ : u ∉ S) : w u = d u
  same (u : Tick) : Parallel w d u
  junk (u : Tick) (i : j.Id) (n : ℤ) (f : Face) (l : Front) (k : ℤ) (_ : ¬Tone.Admits u.n k) :
    (w u).fork i n f l k = (d u).fork i n f l k
  play (i : j.Id) (n : ℤ) (_ : active s z n) :
    d.coil i n = P i (freeze s z n) (w.coil i n)
  skip (i : j.Id) (n : ℤ) (_ : ¬active s z n) : d.coil i n = w.coil i n

section
variable (s z) (S : Set Tick) (w : World j) (P : Op j)

open Classical in
def forks (u : Tick) (i : j.Id) (n : ℤ) : Fork :=
  if u ∈ S ∧ active s z n then
    fun f l k => if Tone.Admits u.n k then
      coef (Tone.ofNK u.n k u.δ) (P i (freeze s z n) (w.coil i n) (.front f l))
    else (w u).fork i n f l k
  else (w u).fork i n

def splice : World j :=
  fun u => ((w u).chord, (w u).ink, (w u).phase, (w u).notes, forks s z S w P u)

lemma fork (u) : (splice s z S w P u).fork = forks s z S w P u := rfl

lemma bg (i : j.Id) (n : ℤ) (l : BG) (t : Tone) :
    coef t ((splice s z S w P).coil i n (.bg l)) = coef t (w.coil i n (.bg l)) := by
  funext x
  cases l <;> simp only [World.coil_bulk, World.coil_port] <;> rfl

lemma splice_spec (hp : ∀ i n p, Clip S p (P i n p)) : Splice s z S w (splice s z S w P) P where
  off u hu := by
    have e : forks s z S w P u = (w u).fork := by funext i n; simp [forks, hu]
    unfold splice
    rw [e]
    rfl
  same _ := ⟨rfl, rfl, rfl, rfl⟩
  junk u i n f l k hk := by
    rw [fork, forks]
    split
    · simp [hk]
    · rfl
  play i n hn := by
    funext l
    apply Rows.ext
    intro t
    have h := hp i (freeze s z n) (w.coil i n)
    cases l with
    | bg l => rw [bg, h.bg]
    | front f l =>
      rw [coil_front, fork]
      by_cases ht : t.tick ∈ S
      · simp [forks, ht, hn, t.admits]
      · rw [← h.off _ _ _ ht, coil_front]
        simp [forks, ht]
  skip i n hn := by
    funext l
    apply Rows.ext
    intro t
    cases l with
    | bg => rw [bg]
    | front =>
      rw [coil_front, coil_front, fork]
      simp [forks, hn]

lemma splice_echo (hw : Shape s.v s.pin w)
    (hp : s.pin = true → z.δ = false → w.primal = w)
    (u : Tick) (hu : u ∈ S) (he : late s u = late s z) :
    Echoing j (late s u) (splice s z S w P u).fork := by
  rw [Echoing, fork]
  cases hl : late s u
  · have hep : late s z = false := he ▸ hl
    have ha : ∀ n, active s z n := by simp [active, hep]
    have hb (h : s.pin = true) : w.primal = w := hp h (by simpa [late, h] using hep)
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro i n
    simp only [forks, hu, ha, and_self, ↓reduceIte, freeze, hep, Bool.false_eq_true]
    rw [hw.coil_echo hb, hw.fork_echo hl]
  · simp only [↓reduceIte]
    intro i n hn
    have ha : ¬active s z n := fun h => hn.not_ge (h (he ▸ hl))
    simpa [forks, ha] using hw.fork_early (i := i) hl hn
end

variable {w d : ℋ (World j)} {S : Set Tick}

/-- Splice an array of coil edits on a finite set of non-bottom ticks, all
of the same echo type as `z` (`S` may include a variation tick of order 0). -/
lemma run (h : s.Session w z) (hs : S.Finite) (hz : 0 ∉ S)
    (hl : ∀ u ∈ S, late s u = late s z)
    (P : ℋ (Op j)) (hp : Ev (∀ i n p, Clip S p (P i n p))) :
    ∃ d : ℋ (World j), s.Canvas d ∧ Ev (Splice s z S w d P) := by
  let d : ℋ (World j) := splice s z S w P
  have hd : Ev (Splice s z S w d P) := hp.mono fun h => splice_spec s z S w P h
  refine ⟨d, ⟨h.toFits, h.healthy.modify hs hz (hd.mono fun h u hu => (h.off u hu).symm) ?_⟩, hd⟩
  intro u hu
  have h0 := h.healthy.safe u
  refine ⟨h0.chord, h0.ink, h0.phase, h0.notes, ?_⟩
  have hp' : Ev (s.pin = true → z.δ = false → w.primal = w) := by
    rw [Ev.imp_iff, Ev.const_iff]; intro h₁
    rw [Ev.imp_iff, Ev.const_iff]; exact h.primal h₁
  evt [h.healthy.shape, hp'] with hw hp
  exact splice_echo s z S w P hw hp u hu (hl _ hu)

lemma Splice.paint {w d : World j} {P : Op j} (h : Splice s z {z} w d P) :
    Paint z w d :=
  ⟨h.off, h.same z⟩

/-- Most edits are of just one tick; these preserve paving. -/
lemma one [c.Ready] (h : s.Paved w z) (P : ℋ (Op j))
    (hp : Ev (∀ i n p, Clip {z} p (P i n p))) :
    ∃ d : ℋ (World j), s.Paved d z ∧ Ev (Splice s z {z} w d P) := by
  have hz : (0 : Tick) ∉ ({z} : Set Tick) :=
    fun he => h.step_pos.ne (congrArg Tick.n (show (0 : Tick) = z from he))
  obtain ⟨d, hd, eq⟩ := run h.toSession (finite_singleton z) hz (by simp) P hp
  exact ⟨d, h.edit hd.healthy (eq.mono fun q => q.paint.hold), eq⟩

/-! ## Applying coil APIs at an echo -/

lemma before (h : s.Session w z) (i) (n : ℋ ℤ) :
    Coil.Before (s.v.hub i s.b) s.K (w.coil i n) z :=
  Coil.spec_of_works fun t ht => (h.lower t ht).works i n

/-- Negative echoes are already solved: all variation terms vanish on
their zones and primal has already been treated at this order. -/
lemma early [c.Ready] (h : s.Session w z) {n : ℋ ℤ} (hn : Ev (¬active s z n)) :
    Coil.Works (s.v.hub i s.b) s.K (w.coil i n) z := by
  obtain ⟨hl, hn'⟩ := Ev.and_iff.mp (hn.mono inactive)
  obtain ⟨hp, hz⟩ := Bool.and_eq_true_iff.mp (Ev.const_iff.mp hl)
  have ht : (⟨z.n, false⟩ : Tick) < z := by
    rw [lt_iff_le_not_ge, Tick.le_iff, Tick.le_iff, hz]; simp
  have hw := ((h.lower _ ht).works i n).primal_spec (h.hub i)
  rw [show Tick.mk z.n true = z from Tick.ext rfl hz.symm] at hw
  apply hw.congr (h.hub i)
  intro l t _
  unfold Coil.Agrees
  evt [h.healthy.shape, hn'] with hw hn
  intro x hx
  change (if t.δ then 0 else coef t (w.coil i n l)) x = _
  split
  · rename_i ht
    exact (hw.coil_quiet h.toScene (h.seams hp) (by rw [hp, ht]; rfl) hn l x hx).symm
  · rfl

lemma regular {h : Hub} {K : Scale} {p : ℋ Coil} (hp : Coil.Works h K p z) :
    Coil.RegularMean h K p z := by
  intro t ht hk l
  refine ⟨0, Regular.zero, ?_⟩
  evt [hp.mean z (by simp) t ht hk l] with h
  intro x hx
  simp [h x hx]

lemma background [c.Ready] (h : s.Session w z) (i) (n : ℋ ℤ) (t : Tone) (ht : t.tick = z) :
    Coil.Background (s.v.hub i s.b) s.K (w.coil i n) t :=
  h.toCanvas.background i n t (by subst z; exact h.step_pos)

derive_ev Coil.Spec

section
variable {w d : World j} {n : ℤ}

lemma snag_same
    (he : ∀ l, coef t (w.coil i n (.front .outer (.sing l))) =
      coef t (d.coil i n (.front .outer (.sing l)))) :
    w.snag v i n t = d.snag v i n t :=
  funext fun _ => funext fun l => congrArg Complex.re (congrFun (he l) _)

lemma cp_phase_eq
    (he : ∀ B, coef t (w.coil i n (.front .outer (.chi B))) =
      coef t (d.coil i n (.front .outer (.chi B)))) :
    (w.cp v i n).φ t = (d.cp v i n).φ t := by
  simp only [coil_front] at he
  simp only [cp_pitch, he]

end

/-! ## Calibrating amplitudes

In reference coordinates the same `returned` function applies to an
outgoing broadcast in the exterior band and to an outgoing corner amplitude
edit in the core beamlet. It returns the prescribed projection at the
outgoing cut, and zero at the incoming cut. We also have the incoming
version for use in the core.
-/

section
variable (hs : Scene v)
include hs

lemma labels : Labels (j.beam i).o (2*j.w) ⊆ Labels (j.beam i).o (4*j.w) :=
  labels_mono hs.gain

lemma out_sign {x : Pt} (hx : x ∈ v.band i (4*j.w)) :
    j.tv i < x 0 ↔ 0 < Branch.outgoing.sgn * (x 0 - (j.beam i).dec x 0) := by
  have hp := hs.sound.exterior_punct hs.four.2 hx.2 hx.1
  have hl := ((hs.sound.beam_of hs.four.2 i).tube_iff hp le_rfl).mp hx.2
  have ht := ((hs.sound.exterior_clock (Beam.tube_mono hs.four.2 hx.2)).mp hx.1).2
  have hb : |(j.beam i).dec x 0 - j.tv i| < v.half :=
    (labels_time hl).trans_lt (hs.four.2.trans_lt hs.sound.narrow_half)
  simp only [Branch.sgn, one_mul]
  rw [abs_lt] at hb
  rcases le_abs.mp ht with ht|ht <;> constructor <;> intro <;> linarith

lemma sent {p : Tag j (Ten ℂ)} {f : Trace} (h : v.Sent p f)
    (i : j.Id) (n : ℤ) :
    EqOn (f ∘ j.echo n) (j.returned i .outgoing (p i n)) (v.band i (4*j.w)) := by
  intro x hx
  rw [Function.comp_apply, h i n x hx]
  simp only [Job.returned, out_sign hs hx]

variable [c.Ready] {y : Pt} (hy : y ∈ Labels (j.beam i).o (2*j.w))
include hy

lemma cut_returned (B : Branch) (T : Trace) :
    j.returned i B T (v.cutPt i B y) = j.project i y (v.cutTime i B) (T y) := by
  have hy := labels hs hy
  simp [Job.returned, hs.cut_dec hy, hs.cut_time, hs.cut_sign hy]

lemma cut_in (T : Trace) :
    j.returned i .outgoing T (v.cutPt i .incoming y) = 0 := by
  have hy := labels hs hy
  have h := hs.cut_sign hy .incoming
  simp only [Job.returned, hs.cut_dec hy, hs.cut_time]
  apply ite_eq_right
  simp only [Branch.sgn] at h ⊢
  linarith only [h]

end

/-- The change of amplitude in a node at a tone, expressed through
projected vertex data. -/
def Heard (v : j.Venue) (w d : World j) (i : j.Id) (n : ℤ) (t : Tone) (B : Branch)
    (T : Trace) : Prop :=
  EqOn ((d.cp v i n).a t - (w.cp v i n).a t) (j.returned i B T)
    (v.beamlet i (4*j.w))

section
variable [c.Ready]

/-- Outer faces changed by tuning — read the homogeneous amplitude response
at a tone in the beamlet. -/
lemma hear (h : s.Fits) {n : ℋ ℤ} {B : Branch} {A : ℋ Tip}
    (ht : t.tick = z)
    (htip : Tip.OK (s.v.hub i s.b) s.K z A)
    (he : Ev (∀ l, d.coil i n (.front .outer l) =
      Coil.tune (s.v.hub i s.b) (w.coil i n) z B A (.front .outer l))) :
    Ev (Heard s.v w d i n t B (A t.k)) := by
  have hb : s.b < j.w := by linarith only [h.margin, h.sound.pos]
  evt [(htip.good t ht).support j.w hb, he] with hs he
  intro x hx
  rw [← h.toScene.returned B hs hx]
  funext l
  simp only [Pi.sub_apply, cp_a, Coil.amp]
  rw [he]
  simp [Coil.tune, editFace_hit ht, smul_add]

variable {w d : World j} {n : ℤ} {B : Branch} {T : Trace}

lemma Heard.cut (hs : Scene v) (h : Heard v w d i n t B T) {y}
    (hy : y ∈ Labels (j.beam i).o (2*j.w)) :
    d.cpA v t B i n y - w.cpA v t B i n y = j.project i y (v.cutTime i B) (T y) :=
  (h (hs.cut_beamlet (labels hs hy) B)).trans (cut_returned hs hy B T)

lemma Heard.incoming (hs : Scene v) (h : Heard v w d i n t .outgoing T) {y}
    (hy : y ∈ Labels (j.beam i).o (2*j.w)) :
    d.cpA v t .incoming i n y = w.cpA v t .incoming i n y :=
  sub_eq_zero.mp ((h (hs.cut_beamlet (labels hs hy) .incoming)).trans (cut_in hs hy T))

end

section
variable {w d : World j} {n : ℤ}

lemma cpA_same (he : w.coil i n = d.coil i n) (t : Tone) (B : Branch) :
    w.cpA v t B i n = d.cpA v t B i n := by
  funext y l
  simp only [cpA, Function.comp_apply, cp_a, he]

lemma epA_same (h : Parallel w d t.tick) (B : Branch) :
    w.epA v t B = d.epA v t B := by
  rw [epA, epA, A_eq, A_eq, h.notes]

end

/-! ## The amplitude step

A Lit state also satisfying exterior waves and incidence is `Playing`.
Here the corner rows are still Open, and we may still have to match at
both cuts. We will:
1. tune the core to match at incoming cuts;
2. finish it (solve also the inner column), reaching state `Closed`;
3. broadcast an outgoing correction into the exterior.

All cuts here need only match at positive harmonics.
-/

structure Playing (s : Track j) (w : ℋ (World j)) (z : Tick) : Prop
    extends s.Lit w z where
  singing : s.Singing w z

/-- Matching at cuts of one type. -/
def Aligned (s : Track j) (w : ℋ (World j)) (z : Tick) (B : Branch) : Prop :=
  ∀ t : Tone, t.tick = z → 0 < t.k →
    Ev (Tag.Along (w.epA s.v t B) (w.cpA s.v t B))

/-- Finished corner solve. Only outgoing matching remains. -/
structure Closed (s : Track j) (w : ℋ (World j)) (z : Tick) : Prop
    extends Playing s w z where
  incoming : Aligned s w z .incoming
  works (i : j.Id) (n : ℋ ℤ) : Coil.Works (s.v.hub i s.b) s.K (w.coil i n) z

lemma Closed.runs_both [c.Ready] (h : Closed s w z) (ho : Aligned s w z .outgoing) :
    s.Runs w z :=
  h.toLit.runs h.singing h.works fun t ht hk =>
    fun | .incoming => h.incoming t ht hk | .outgoing => ho t ht hk

/-- Amplitude edits will preserve the two slower channels in the core. -/
structure Still (p q : Coil) : Prop where
  sing (l : IdS) (t : Tone) :
    coef t (p (.front .outer (.sing l))) = coef t (q (.front .outer (.sing l)))
  phase (B : Branch) (t : Tone) :
    coef t (p (.front .outer (.chi B))) = coef t (q (.front .outer (.chi B)))

lemma Splice.still {P : Op j} {w d : World j} (h : Splice s z S w d P)
    (hp : ∀ i n p, Still p (P i n p)) (i) (n) : Still (w.coil i n) (d.coil i n) := by
  by_cases hn : active s z n
  · rw [h.play i n hn]
    apply hp
  · rw [h.skip i n hn]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma Playing.splice [c.Ready] (h : Playing s w z) (hd : s.Tunic d z)
    {P : ℋ (Op j)} (e : Ev (Splice s z {z} w d P))
    (hp : Ev (∀ i n p, Still p (P i n p))) :
    Playing s d z := by
  have e' := e.mono fun h => h.paint
  refine ⟨h.toLit.paint hd e' ?_ ?_, h.singing.paint e'⟩
  · evt [e, hp]
    exact fun t _ i n => snag_same fun l => (e.still hp i n).sing l t
  · evt [e, hp]
    exact fun t _ i n => cp_phase_eq fun B => (e.still hp i n).phase B t

/-- Suffices to check alignment at active echoes: both sides
automatically vanish at early echoes. -/
lemma aligned [c.Ready] (h : s.Shell w z) {B : Branch}
    (ha : ∀ t : Tone, t.tick = z → 0 < t.k → ∀ i (n : ℋ ℤ), Ev (active s z n) →
      Ev (EqOn (w.epA s.v t B i n) (w.cpA s.v t B i n) (Labels (j.beam i).o (2*j.w)))) :
    Aligned s w z B := by
  rintro t rfl hk
  unfold Tag.Along
  refine Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n => ?_
  by_cases hn : Ev (active s t.tick n)
  · exact ha t rfl hk i n hn
  evt [Ev.not_iff.mpr hn, (h.cut_ext t B).1.beat,
    (h.cut_node (t := t) le_rfl B).1.beat] with hn ep cp
  obtain ⟨hl, hn⟩ := inactive hn
  change (s.pin && t.δ) = true at hl
  specialize ep i n
  specialize cp i n
  rw [ite_eq_left hl] at ep cp
  intro y hy
  exact (ep hn (labels h.toScene hy)).trans (cp hn (labels h.toScene hy)).symm

/-! ### Resolving amplitude mismatches -/

lemma trace_zero (h : Hub) (K : Scale) : Trace.OK h K 0 :=
  ⟨Regular.zero, fun _ _ => Ev.all fun _ _ hn => False.elim (hn rfl)⟩

lemma trace_star {h : Hub} {K : Scale} {T : ℋ Trace} (ht : Trace.OK h K T) :
    Trace.OK h K (star T) := by
  refine ⟨ht.regular.clm (starL' ℝ).toContinuousLinearMap, fun e he => ?_⟩
  evt [ht.support e he] with hs
  intro y hy hn
  apply hs y hy
  intro he
  exact hn (by rw [Pi.star_apply, he, star_zero])

abbrev Packets (j : Job c) := Tone → Tag j (Ten ℂ)

/-- Assemble tip data from the positive tones. -/
def load (z : Tick) (P : Packets j) : Horn j :=
  fun i n k => if 0 < k then P (Tone.ofNK z.n k z.δ) i n
    else if k < 0 then star (P (Tone.ofNK z.n (-k) z.δ) i n) else 0

lemma load_real (P : Packets j) (z : Tick) (i n k) :
    load z P i n (-k) = star (load z P i n k) := by
  rcases lt_trichotomy k 0 with h|rfl|h
  · simp [load, h, h.not_gt]
  · simp [load]
  · simp [load, h, h.not_gt]

lemma load_pos (P : Packets j) (ht : t.tick = z) (hk : 0 < t.k) (i n) :
    load z P i n t.k = P t i n := by
  simp [load, hk, ← ht]

lemma load_tip {P : ℋ (Packets j)} (i : j.Id) (n : ℋ ℤ)
    (hp : ∀ t : Tone, t.tick = z → 0 < t.k → Trace.OK (s.v.hub i s.b) s.K (P t i n)) :
    Tip.OK (s.v.hub i s.b) s.K z (load z P i n) where
  good t ht := by
    rcases lt_trichotomy t.k 0 with h|h|h
    · have he := t.tick_opp.trans ht
      have hk : 0 < t.opp.k := by simpa using h
      simp_rw [show t.k = -t.opp.k by simp, load_real, load_pos _ he hk]
      exact trace_star (hp _ he hk)
    · simp only [load, h, lt_self_iff_false, ↓reduceIte]
      exact trace_zero ..
    · simp_rw [load_pos _ ht h]
      exact hp _ ht h
  real t _ := Ev.all fun y _ => by rw [load_real, Pi.star_apply]
  mean _ _ _ := Ev.all fun _ _ => by simp [load]

/-- The incoming or outgoing mismatch. Sign convention for the two corrections:
add incoming radiation in the core, add outgoing radiation in the exterior. -/
def mismatch (v : j.Venue) (w : World j) (t : Tone) : Branch → Tag j (Ten ℂ)
  | .incoming => w.epA v t .incoming - w.cpA v t .incoming
  | .outgoing => w.cpA v t .outgoing - w.epA v t .outgoing

structure Answer (s : Track j) (w : ℋ (World j)) (z : Tick) (B : Branch) (t : Tone)
    (p : ℋ (Tag j (Ten ℂ))) : Prop where
  good : Tag.Good s.K (late s z) p
  tight : Tag.Tight s.v s.b p
  trace (i : j.Id) (n : ℋ ℤ) : Trace.OK (s.v.hub i s.b) s.K (p i n)
  along : Ev (Tag.Along (s.v.projectTag B p) (mismatch s.v w t B))

/-- Data whose projections bridge a mismatch at the cuts. -/
def Response (s : Track j) (w : ℋ (World j)) (z : Tick) (B : Branch)
    (P : ℋ (Packets j)) : Prop :=
  ∀ t : Tone, t.tick = z → 0 < t.k → Answer s w z B t (P t)

lemma answer [c.Ready] (h : s.Shell w z) (B : Branch) (ht : t.tick = z) :
    ∃ p : ℋ (Tag j (Ten ℂ)), Answer s w z B t p := by
  subst z
  obtain ⟨ep, ea⟩ := h.cut_ext t B
  obtain ⟨cp, ca⟩ := h.cut_node (t := t) le_rfl B
  have good : Tag.Good s.K (late s t.tick) (mismatch s.v w t B) := by
    cases B
    · exact ep.sub cp
    · exact cp.sub ep
  have tight : Tag.Tight s.v s.b (mismatch s.v w t B) := by
    cases B
    · exact ea.sub ca
    · exact ca.sub ea
  obtain ⟨q, hg, ha, he, ht⟩ := h.toScene.relay h.width good tight B
  exact ⟨q, hg, ha, ht, he⟩

/-- Resolve mismatches into vertex data using `Scene.relay`, both suitable as
broadcast tags (`Good`, `Tight`) and as corner inputs (`Trace.OK`). -/
lemma response [c.Ready] (h : s.Shell w z) (B : Branch) :
    ∃ P : ℋ (Packets j), Response s w z B P := by
  choose! q hq using fun (t : Tone) ht => answer (t := t) h B ht
  exact ⟨fun t => q t, fun t ht _ => hq t ht⟩

/-! ### Substeps of `complete` -/

/-- Calibrate incoming amplitudes in all nodes. -/
lemma Playing.tune [c.Ready] (h : Playing s w z) :
    ∃ d : ℋ (World j), Ev (Paint z w d) ∧ Playing s d z ∧ Aligned s d z .incoming := by
  obtain ⟨P, hp⟩ := response h.toShell .incoming
  have tip (i) (n : ℋ ℤ) :
      Tip.OK (s.v.hub i s.b) s.K z (load z P i n) :=
    load_tip i n fun t ht hk => (hp t ht hk).trace i n
  obtain ⟨d, hd, e⟩ := one h.toPaved
    (fun i n p => Coil.tune (s.v.hub i s.b) p z .incoming (load z P i n))
    (Ev.all fun _ _ _ => Clip.edit (mem_singleton z))
  have hd' : s.Tunic d z := by
    refine ⟨hd, fun i n => ?_⟩
    by_cases hn : Ev (active s z n)
    · have eq := (e.and hn).mono fun ⟨e, hn⟩ => e.play i n hn
      evrw [eq]
      exact (h.node i n).tune_spec (h.hub i) h.step_pos _ (tip i _)
    · exact works_open (early hd.toSession (Ev.not_iff.mpr hn))
  refine ⟨d, e.mono (fun q => q.paint), h.splice hd' e ?_, aligned hd'.toShell ?_⟩
  · refine Ev.all fun _ _ _ => ⟨?_, ?_⟩ <;>
      simp [Coil.tune, editFace_fr]
  intro t ht hk i n hn
  have heard := hear (w := w) (d := d) (n := n) (B := .incoming)
    h.toFits ht (tip i (freeze s z n)) (by
      evt [e, hn]
      rw [e.play i n hn]
      exact fun _ => rfl)
  have a := hp t ht hk
  evt [heard, e, a.along, a.good.beat] with heard e along beat
  intro y hy
  rw [← epA_same (e.same _)]
  have he : P t i (freeze s z n) y = P t i n y := by
    specialize beat i n
    unfold freeze
    split
    · rfl
    · rename_i hf
      rw [ite_eq_right hf] at beat
      exact (beat (labels h.toScene hy)).symm
  have add := heard.cut h.toScene hy
  rw [load_pos _ ht hk, he] at add
  exact (sub_left_inj.mp (add.trans (along i n hy))).symm

/-- Finish the new column. The amplitude adjustment returns along outgoing
rays only, so incoming matching is preserved. -/
lemma Playing.finish [c.Ready] (h : Playing s w z)
    (hi : Aligned s w z .incoming) (hc : s.CanEnd w z) :
    ∃ d : ℋ (World j), Ev (Paint z w d) ∧ Closed s d z ∧
      Ev (∀ i n, active s z n →
        d.coil i n = Coil.finish (s.v.hub i s.b) s.K.val (w.coil i n) z) := by
  obtain ⟨d, hd, e⟩ := one h.toPaved
    (fun i _ p => Coil.finish (s.v.hub i s.b) s.K.val p z)
    (Ev.all fun _ _ _ =>
      Clip.trans (Clip.edit (mem_singleton z)) (Clip.edit (mem_singleton z)))
  have done (i) (n : ℋ ℤ) :=
    (h.node i n).finish_spec (h.hub i) h.step_pos (h.mean i n) (hc i n)
  have hw (i) (n : ℋ ℤ) : Coil.Works (s.v.hub i s.b) s.K (d.coil i n) z := by
    by_cases hn : Ev (active s z n)
    · have eq := (e.and hn).mono fun ⟨e, hn⟩ => e.play i n hn
      evrw [eq]
      exact (done i n).2
    · exact early hd.toSession (Ev.not_iff.mpr hn)
  have ht : s.Tunic d z := ⟨hd, fun i n => works_open (hw i n)⟩
  refine ⟨d, e.mono (fun q => q.paint), ⟨h.splice ht e ?_, ?_, hw⟩, e.mono fun q => q.play⟩
  · refine Ev.all fun _ _ _ => ⟨?_, ?_⟩ <;>
      simp [Coil.finish, Coil.tune, editFace_fr]
  · apply aligned ht.toShell
    intro t ht hk i n hn
    have heard := hear (w := w) (d := d) (n := n) (B := .outgoing)
      h.toFits ht (done i n).1 (by
        evt [e, hn]
        rw [e.play i n hn]
        intro l
        apply Rows.ext
        simp [Coil.finish, editFace_fr])
    evt [heard, e, hi t ht hk] with heard e hi
    intro y hy
    rw [heard.incoming h.toScene hy, ← epA_same (e.same _)]
    exact hi i n hy

/-- All conditions through this tick, with health of the result. -/
structure Full (s : Track j) (w : ℋ (World j)) (z : Tick) : Prop
    extends s.Session w z where
  runs : s.Runs w z

def Sends (s : Track j) (w d : ℋ (World j)) (z : Tick) (P : ℋ (Packets j)) : Prop :=
  ∀ t : Tone, t.tick = z → 0 < t.k →
    Ev (s.v.Sent (P t) (d.scroll.A t - w.scroll.A t))

/-- Broadcast an outgoing correction. `Sends` also records its effect in the
whole exterior band (not only cuts); useful after the pin shift. -/
lemma Closed.send [c.Ready] (h : Closed s w z)
    {P : ℋ (Packets j)} (hp : Response s w z .outgoing P) :
    ∃ d : ℋ (World j), Ev (Score z w d) ∧ Full s d z ∧ Sends s w d z P := by
  obtain ⟨d, hd, e, ha, hm⟩ := h.toFits.broadcast h.healthy h.step_pos h.singing (fun t => P t)
    (fun t ht hk => ⟨(hp t ht hk).good, (hp t ht hk).tight⟩)
  have h' := h.toLit.score hd e
  refine ⟨d, e, ⟨h'.toSession, h'.runs ha ?_ ?_⟩, hm⟩
  · intro i n
    have eq := e.mono fun e => e.hold.coil e.fork i n
    evrw [← eq]
    exact h.works i n
  intro t ht hk B
  evt [hm t ht hk, e, h.incoming t ht hk, (hp t ht hk).along] with hm e hi ho
  intro i n y hy
  rw [← cpA_same (e.hold.coil e.fork i n)]
  have ef : d.epA s.v t B i n y - w.epA s.v t B i n y = _ :=
    sent h.toScene hm i n (h.toScene.cutPt_mem i B (labels h.toScene hy))
  cases B with
  | incoming =>
    rw [cut_in h.toScene hy] at ef
    exact (sub_eq_zero.mp ef).trans (hi i n hy)
  | outgoing =>
    rw [cut_returned h.toScene hy] at ef
    exact sub_left_inj.mp (ef.trans (ho i n hy))

/-! ## The circular second row

In `second`, at this special tick the exterior fast solve works with
zero notes. Also cut the amplitude in the cores. It will stay silent
even when finishing the corners. Hence matching at both cuts is automatic.
-/

section

lemma second_active (s : Track j) (n) : active s ⟨2, false⟩ n := by simp [active, late]

variable [c.Ready]

lemma silent (h : s.Fits) (hh : s.Halt w) (he : Ev ((w ⟨2, false⟩).notes = 0)) (B : Branch) :
    Aligned s w ⟨2, false⟩ B := by
  intro t ht _
  unfold Tag.Along
  refine Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n => ?_
  evt [Ev.forall_finite.mpr (hh i n t ht), he] with hh he
  intro y hy
  unfold epA mark cpA
  rw [A_eq, ht, he]
  funext l
  simp [cp_a, hh l _ (loc_punct (h.toScene.cut_room (labels h.toScene hy) B) _)]

variable (hf : s.Funded) (h1 : j.order = 1)
include hf h1

lemma Playing.clip (h : Playing s w ⟨2, false⟩) (ho : s.Opening w) :
    ∃ d : ℋ (World j), Ev (Paint ⟨2, false⟩ w d) ∧ Playing s d ⟨2, false⟩ ∧ s.Halt d := by
  obtain ⟨d, hd, e⟩ := one h.toPaved
    (fun _ _ p => p.cutTwo) (Ev.all fun _ _ _ => Clip.edit (mem_singleton _))
  have e₁ := e.mono fun q => q.paint
  have e₂ := e.mono fun q i n => q.play i n (second_active _ _)
  have hs := hf.second_cut h1 h.toShell ho hd.healthy e₁ e₂
  refine ⟨d, e₁, h.splice ⟨hd, hs.node⟩ e ?_, ?_⟩
  · refine Ev.all fun _ _ _ => ⟨?_, ?_⟩ <;>
      simp [Coil.cutTwo, editFace_fr]
  intro i n t ht l
  evt [e₂]
  rw [e₂]
  intro x _
  simp [Coil.amp, Coil.cutTwo, editFace_hit ht]

end

/-! ## Resonance windows

Pins allow editing several lower ticks. We again use splice, now on
the whole window. Lower inner-face changes are invisible to matching
to the exterior; for a Shift we will separately treat its amplitude
change at the side order.
-/

/-- Full solution conditions at a tick except amplitude matching.
This is a useful pause at a side order after splicing, before broadcasting
the change to the exterior. -/
structure Pause (s : Track j) (w : ℋ (World j)) (z : Tick) : Prop where
  reads : Ev (Reads s.r w z)
  dug : Dug s.K w z
  eik (t : Tone) (_ : t.tick = z) : Ev (Eik s.v w t)
  wave (t : Tone) (_ : t.tick = z) : Ev (Wave s.v w t)
  incident (t : Tone) (_ : t.tick = z) : Incident s.v s.K s.e s.u w t
  sync (t : Tone) (_ : t.tick = z) : Ev (PhaseSync s.v w t)
  works (i : j.Id) (n : ℋ ℤ) : Coil.Works (s.v.hub i s.b) s.K (w.coil i n) z

lemma Pause.playing (h : Pause s w z) (hw : s.Session w z) : Playing s w z :=
  let paved : s.Paved w z := ⟨hw, h.reads, h.dug⟩
  let tunic : s.Tunic w z := ⟨paved, fun i n => works_open (h.works i n)⟩
  let sounded : s.Sounded w z :=
    ⟨tunic, fun t ht _ => h.wave t ht, fun i n => (h.works i n).mean z (by simp)⟩
  ⟨⟨sounded, h.eik, h.sync⟩, fun t ht _ => h.wave t ht, h.incident⟩

/-- Non-fork data fixed. -/
def Flat (w d : World j) : Prop := ∀ z, Parallel w d z

lemma Flat.read {w d : World j} (h : Flat w d) :
    ReadSame z w d ∧ (w z).ink = (d z).ink :=
  ⟨⟨fun t _ => (h t).chord, fun t _ _ => (h t).phase, fun t _ _ => (h t).notes⟩, (h z).ink⟩

section
variable [c.Ready] (hw : s.Canvas w) (hd : s.Canvas d)
include hw hd

lemma carry_read
    (e : Ev (ReadSame z w d ∧ (w z).ink = (d z).ink))
    (hr : Ev (Reads s.r w z)) (hg : Dug s.K w z) :
    Ev (Reads s.r d z) ∧ Dug s.K d z := by
  constructor
  · evt [hw.healthy.shape, hd.healthy.shape, hw.force.smooth, hr, e] with a b g hr e
    exact hr.replace a b hw.toScene g e.1 e.2
  · exact hg.congr fun t ht => e.mono fun q => (q.1.chord t ht).symm

/-- Resonance edits at a lower tick: non-fork data and outer phase unchanged,
node works. Then all conditions are preserved except possibly amplitude matching. -/
lemma pause (e : Ev (Flat w d)) (h : s.Runs w z)
    (hp : Ev (∀ (t : Tone), t.tick = z → ∀ i n B,
      coef t ((w.coil i n).chi .outer B) = coef t ((d.coil i n).chi .outer B)))
    (hn : ∀ i (n : ℋ ℤ), Coil.Works (s.v.hub i s.b) s.K (d.coil i n) z) :
    Pause s d z := by
  obtain ⟨hr, hg⟩ := carry_read hw hd (e.mono fun h => h.read) h.reads h.dug
  refine ⟨hr, hg, ?_, ?_, ?_, ?_, hn⟩
  · intro t ht
    evt [hw.healthy.shape, hd.healthy.shape, e, h.eik t ht] with a b e h
    exact h.replace a b (fun t _ => (e t).chord) (fun t _ => (e t).phase)
  · intro t ht
    evt [hw.healthy.shape, hd.healthy.shape, e, h.wave t ht] with a b e h
    exact h.replace a b (fun t _ => e t)
  · intro t ht
    apply (h.incident t ht).congr hw.pos fun u _ => e.mono fun q => (q u).chord.symm
    evt [e]
    rw [A_eq, A_eq, (e _).notes]
  · intro t ht
    evt [e, hp, h.sync t ht] with e hp h
    apply h.2.transfer (e _).phase.symm
    exact fun i n B x _ => congrFun (hp t ht i n B) x

end

lemma Pause.runs (hp : Pause s d z) (h : s.Runs w z) (e : Ev (Flat w d))
    (ha : Ev (∀ (t : Tone), t.tick = z → ∀ i n l,
      coef t ((w.coil i n).amp .outer l) = coef t ((d.coil i n).amp .outer l))) :
    s.Runs d z := by
  refine ⟨hp.reads, hp.dug, hp.eik, hp.wave, hp.incident, ?_, hp.works⟩
  intro t ht
  evt [h.sync t ht, hp.sync t ht, e, ha] with h p e ha
  exact ⟨h.1.transfer (by rw [A_eq, A_eq, (e _).notes])
    (fun i n l x _ => congrFun (ha t ht i n l) x), p⟩

lemma pave [c.Ready] (hw : s.Paved w z) (hd : s.Canvas d)
    (hz : z.δ = true) (low : ∀ t < z, s.Runs d t)
    (e : Ev (ReadSame z w d ∧ (w z).ink = (d z).ink)) : s.Paved d z := by
  obtain ⟨hr, hg⟩ := carry_read hw.toCanvas hd e hw.reads hw.dug
  exact ⟨⟨hd, hw.step_pos, low, by simp [hz]⟩, hr, hg⟩

/-! ### Window geometry -/

open Control

variable {N : ℕ} {y : ℋ (Signal j)}

def bar (N : ℕ) : Tick := ⟨N, true⟩
def side (N : ℕ) : Tick := ⟨N-1, true⟩

def window (N : ℕ) := Icc (⟨N-4, true⟩ : Tick) (bar N)

lemma bar_mem (N) : bar N ∈ window N := ⟨⟨Nat.sub_le .., le_rfl⟩, le_rfl⟩

lemma side_mem (N) : side N ∈ window N :=
  ⟨⟨Nat.sub_le_sub_left (by decide) _, le_rfl⟩, ⟨Nat.sub_le .., le_rfl⟩⟩

lemma side_lt (hn : 4 ≤ N) : side N < bar N :=
  lt_of_le_not_ge (side_mem N).2 fun h => (Nat.sub_lt (show 0 < N by omega) (by decide)).not_ge h.1

lemma late_run (h : s.Session w (bar N)) (P : ℋ (Op j))
    (hp : Ev (∀ i n p, Clip (window N) p (P i n p))) :
    ∃ d : ℋ (World j), s.Canvas d ∧ Ev (Splice s (bar N) (window N) w d P) := by
  have hz : 0 ∉ window N := fun hz => (show ¬true ≤ false by decide) hz.1.2
  have hl (u) (hu : u ∈ window N) : late s u = late s (bar N) := by
    rw [late, show u.δ = true from le_antisymm hu.2.2 hu.1.2]; rfl
  exact run h (finite_Icc ..) hz hl P hp

section
variable {w d : World j} {P : Op j} {n : ℤ}

lemma Splice.late (h : Splice s (bar N) S w d P) (hp : s.pin = true) (i) (hn : 0 ≤ n) :
    d.coil i n = P i n (w.coil i n) := by
  rw [h.play i n (fun _ => hn)]
  simp [freeze, Reeds.late, bar, hp]

lemma Splice.early (h : Splice s (bar N) S w d P) (hp : s.pin = true) (i) (hn : n < 0) :
    d.coil i n = w.coil i n :=
  h.skip i n fun ha => hn.not_ge (ha (by simp [Reeds.late, bar, hp]))

end

lemma fine_regular {K : Scale} (hy : Fine K y) (h : Hub) (i : j.Id) (n : ℋ ℤ) :
    Regular K.g h.unit (y i n) := by
  refine ⟨fun x hx => hy.sym i n x (hx.mono fun q => q.2), ?_⟩
  have hs : IsCompact (h.barrel 1 ∩ {x | rad x = 1}) :=
    (h.compact_barrel 1).inter_right (isClosed_eq continuous_rad continuous_const)
  evt [hy.smooth] with hsmooth
  have ha : AllSmooth (h.barrel 1 ∩ {x | rad x = 1}) (y i n) :=
    AllSmooth.compact hs fun x hx => hsmooth i n x hx.2
  exact fun x hx => ha x (hx.mono fun q => ⟨⟨le_of_lt q.1, q.2.le⟩, q.2⟩)

/-! ## Quiet-start resonance adjustment -/

lemma phase_cut [c.Ready] (h : s.Fits) (w : World j) (n : ℤ) (t : Tone)
    {x} (hx : x ∈ Labels (j.beam i).o (2*j.w)) (B : Branch) :
    let u := s.v.loc i (s.v.cutPt i B x)
    w.cpΦ s.v t B i n x =
      (if t = 0 then u 0 else 0) + rad u * (coef t ((w.coil i n).chi .outer B) u).re := by
  have hx := labels h.toScene hx
  intro u
  have hu := loc_punct (h.toScene.cut_room hx B) s.b
  have hl : (s.v.hub i s.b).label B u = x := h.toScene.cut_label hx B _
  have hc := h.sound.iris_cap h.ground i (show (s.v.hub i s.b).label B u ∈ _ from hl.symm ▸ hx)
  have hm := ((h.hub i).mix_ray hu hc (w.coil i n) t).eq_of_nhds
  change ((if t = 0 then (u 0 : ℂ) else 0) + rad u •
    coef t ((w.coil i n).mix (s.v.hub i s.b) .outer) u).re = _
  rw [hm, Complex.real_smul]
  split <;> simp [u]

lemma edit_nothing {f} {F : Edit} {p q : Coil} (e : p = q) (h : ∀ l t x, F l t x = 0) :
    Coil.editFace p z f F = q := by
  have hf : F = 0 := by funext l t x; exact h l t x
  rw [hf, editFace_zero, e]

lemma toggle_zero (h : Hub) (p : Coil) (N : ℕ) : Test.toggle h p 0 N = p := by
  refine edit_nothing (edit_nothing rfl ?_) ?_ <;>
    rintro (_|_|_) t x <;> simp

/-- Toggle also directly fills the phase mismatch at the pins. -/
lemma toggle_in [c.Ready] (h : s.Fits) (ht : t.tick = bar N) (hk : t.k = 0)
    {w d : World j} {y : Signal j}
    (e : ∀ i n, d.coil i n = Test.toggle (s.v.hub i s.b) (w.coil i n) (y i n) N) :
    Tag.Along (d.cpΦ s.v t .incoming - w.cpΦ s.v t .incoming) y := by
  intro i n x hx
  have hr := loc_punct (h.toScene.cut_room (labels h.toScene hx) .incoming) s.b
  have hl := h.toScene.cut_label (labels h.toScene hx) .incoming s.b
  simp only [Pi.sub_apply, phase_cut h _ n t hx]
  rw [e]
  rw [Coil.chi, Test.toggle, editFace_fr, editFace_fr]
  simp [Coil.chi, ht, bar, hk, hl, -Complex.ofReal_inv,
    ← Complex.ofReal_mul, mul_add, mul_inv_cancel_left₀ hr.2.ne']

def Faces (w d : World j) (z : Tick) : Prop :=
  ∀ i n, (w z).fork i n .outer = (d z).fork i n .outer

lemma Splice.faces {w d : World j} {P : Op j} (h : Splice s z S w d P) (u : Tick)
    (he : ∀ t : Tone, t.tick = u → ∀ i n l,
      coef t (w.coil i n (.front .outer l)) = coef t (d.coil i n (.front .outer l))) :
    Faces w d u := by
  intro i n
  funext l k
  by_cases hk : Tone.Admits u.n k
  · have ht : (Tone.ofNK u.n k u.δ).tick = u :=
      Tick.ext (Tone.n_ofNK hk _) rfl
    simpa only [coil_front, ht, Tone.k_ofNK hk] using he _ ht i n l
  · exact h.junk _ _ _ _ _ _ hk

/-- In this case the only changes besides inner data are at top phase;
the mean equations are preserved (`Sounded.replace`). -/
lemma still_sounded [c.Ready] (h : s.Sounded w z) (hd : s.Shell d z)
    (hz : z.δ = true) (e : Ev (Flat w d))
    (hl : Ev (∀ u < z, Faces w d u))
    (hs : Ev (∀ (t : Tone), t.tick = z → ∀ i n,
      w.snag s.v i n t = d.snag s.v i n t)) :
    s.Sounded d z := by
  refine h.replace ⟨?_, hd.node⟩
    ((e.and hl).mono (fun ⟨q, l⟩ u hu => ⟨q u, l u hu⟩))
    (e.mono fun q => ⟨(q z).chord, (q z).ink⟩) hs
  refine pave h.toPaved hd.toCanvas hz (fun u hu => ?_) (e.mono fun q => q.read)
  have low : Ev (∀ t : Tone, t.tick = u → ∀ i n l,
      coef t (w.coil i n (.front .outer l)) = coef t (d.coil i n (.front .outer l))) := by
    evt [hl]
    intro t ht i n l
    rw [coil_front, coil_front, ht, hl u hu i n]
  have r := h.lower u hu
  have p := pause h.toCanvas hd.toCanvas e r
    (low.mono fun q t ht i n B => q t ht i n (.chi B))
    (fun i n => open_works (hd.node i n) hu)
  exact p.runs r e (low.mono fun q t ht i n l => q t ht i n (.amp l))

/-! ## Transmitting a pin shift

Between the node edit (via `Coil.shift`) and the exterior edit
(broadcast), we have a `Pulse`. It includes the outgoing horn and
all lower comparisons at the core, and a promise (jump condition)
for the phase comparison once new top rows are constructed.
-/

/-- Information right after the core edit at a pin shift. -/
structure Bend (N : ℕ) (w u : World j) (A : Horn j) : Prop where
  window : Window N w u
  flat : Flat w u
  early (i : j.Id) (n : ℤ) (_ : n < 0) : A i n = 0
  still (i : j.Id) (n : ℤ) : Still (w.coil i n) (u.coil i n)
  amp (t : Tone) (_ : t.tick ≠ side N) (i : j.Id) (n : ℤ) (l : IdS) :
    coef t ((w.coil i n).amp .outer l) = coef t ((u.coil i n).amp .outer l)

structure Pulse (s : Track j) (N : ℕ) (w u : ℋ (World j))
    (y : ℋ (Signal j)) (A : ℋ (Horn j)) : Prop
    extends s.Canvas u where
  bend : Ev (Bend N w u A)
  before (i : j.Id) (n : ℋ ℤ) :
    Coil.Before (s.v.hub i s.b) s.K (u.coil i n) (bar N)
  tip (i : j.Id) (n : ℋ ℤ) : Tip.OK (s.v.hub i s.b) s.K (side N) (A i n)
  heard (t : Tone) (_ : t.tick = side N) :
    Ev (∀ i n, Heard s.v w u i n t .outgoing (A i n t.k))
  burst (i : j.Id) (n : ℋ ℤ) (_ : Ev (0 ≤ n)) :
    Coil.Burst (s.v.hub i s.b) s.K N (s.v.tip s.u i) (y i n) (A i n)
  jump (i : j.Id) (n : ℋ ℤ) (_ : Ev (0 ≤ n)) (p : ℋ Coil)
      (_ : Coil.Open (s.v.hub i s.b) s.K p (bar N))
      (_ : ∀ l t, t.tick < bar N → Coil.Agrees (s.v.hub i s.b) (u.coil i n) p l t) :
    Coil.Jump (s.v.hub i s.b) s.K N (y i n) (w.coil i n) p

lemma clip_shift (h : Hub) (k : ℝ) (p : Coil) (y : Pt → ℝ) (N : ℕ) :
    Clip (window N) p (Coil.shift h k p y N) := by
  let q := Coil.tune h p (side N) .outgoing (Coil.burst h k p y N)
  have hp : Clip (window N) p q := Clip.edit (side_mem N)
  apply hp.trans
  refine ⟨fun _ _ => rfl, ?_⟩
  intro f l t ht
  cases f with
  | outer => rfl
  | inner =>
    have he : ¬(t.δ = true ∧ N - 4 ≤ t.n ∧ t.n < N) := by
      rintro ⟨he, hlo, hhi⟩
      exact ht ⟨⟨hlo, le_of_eq he.symm⟩, ⟨hhi.le, le_of_eq he⟩⟩
    change _ = coef t (q _) + if _ then _ else _
    rw [ite_eq_right he, add_zero]

lemma tune_zero (h : Hub) (p : Coil) (z : Tick) :
    Coil.tune h p z .outgoing 0 = p := by
  refine edit_nothing rfl ?_
  rintro (_|_|_) t x <;> simp [liftTip]

lemma tip_zero (h : Hub) (K : Scale) (z : Tick) : Tip.OK h K z 0 where
  good _ _ := trace_zero h K
  real _ _ := Ev.all (by simp)
  mean _ _ _ := Ev.all fun _ _ => rfl

/-- Apply the core shift across nodes and echoes, producing a pulse
and hence side-amplitude data ready for broadcast. -/
lemma inject [c.Ready] (hf : s.Funded) (hn : 4 ≤ N) (he : Even N) (hy : Fine s.K y)
    (h1 : j.order = 1) (hw : s.Tunic w (bar N)) (ho : s.Opening w) (hh : s.Halt w) :
    ∃ (u : ℋ (World j)) (A : ℋ (Horn j)), Pulse s N w u y A := by
  obtain ⟨u, hu, e⟩ := late_run hw.toSession
    (fun i n p => Coil.shift (s.v.hub i s.b) s.K.val p (y i n) N)
    (Ev.all fun _ _ _ => clip_shift ..)
  let A : ℋ (Horn j) := fun i n =>
    if 0 ≤ n then Coil.burst (s.v.hub i s.b) s.K.val (w.coil i n) (y i n) N else 0
  -- Outer faces are tuned everywhere, since A = 0 at early echoes.
  have outer : Ev (∀ i n l, u.coil i n (.front .outer l) =
      Coil.tune (s.v.hub i s.b) (w.coil i n) (side N) .outgoing (A i n)
        (.front .outer l)) := by
    evt [e]
    intro i n l
    unfold A
    split
    · rename_i hn
      rw [e.late hf.active i hn]
      rfl
    · rename_i hn
      rw [e.early hf.active i (lt_of_not_ge hn), tune_zero]
  have hs (i) (n : ℋ ℤ) := Coil.shift_spec (hf.hub i) hf.width_zero he hn
    (before hw.toSession i n) (hf.round h1 ho i n) (hh i n) (fine_regular hy _ i n)
  have burst (i) (n : ℋ ℤ) (hn : Ev (0 ≤ n)) :
      Coil.Burst (s.v.hub i s.b) s.K N (s.v.tip s.u i) (y i n) (A i n) := by
    have eq : Ev (A i n = _) := hn.mono fun h => ite_eq_left h
    evrw [eq]
    exact (hs i n).1
  have tip (i) (n : ℋ ℤ) : Tip.OK (s.v.hub i s.b) s.K (side N) (A i n) := by
    by_cases hn : Ev (0 ≤ n)
    · exact (burst i n hn).tip
    have eq : Ev (A i n = 0) := (Ev.not_iff.mpr hn).mono fun h => ite_eq_right h
    evrw [eq]
    exact tip_zero ..
  refine ⟨u, A, hu, ?_, ?_, tip, ?_, burst, ?_⟩
  · evt [e, outer]
    refine ⟨e.off, e.same, fun _ _ hn => ite_eq_right hn.not_ge, ?_, ?_⟩
    · intro i n
      constructor <;> intro _ t <;> rw [outer] <;>
        simp [Coil.tune, editFace_fr]
    · intro t ht i n l
      rw [Coil.amp, Coil.amp, outer]
      simp [Coil.tune, editFace_fr, ht]
  · intro i n
    by_cases hn : Ev (0 ≤ n)
    · have eq := (e.and hn).mono fun ⟨q, h⟩ => q.late hf.active i h
      evrw [eq]
      exact (hs i n).2.1
    · have eq := (e.and (Ev.not_iff.mpr hn)).mono
        fun ⟨q, h⟩ => q.early hf.active i (lt_of_not_ge h)
      evrw [eq]
      exact before hw.toSession i n
  · intro t ht
    refine Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n => ?_
    exact hear hw.toFits ht (tip i n) (outer.mono fun h => h i n)
  · intro i n hn p hp ep
    refine (hs i n).2.2 (hw.node i n) hp (fun _ _ _ => strand_refl) ?_
    intro l t ht
    have eq := (e.and hn).mono fun ⟨q, h⟩ => q.late hf.active i h
    evrw [← eq]
    exact ep l t ht

def packets (A : Horn j) : Packets j := fun t i n => A i n t.k

variable {A : ℋ (Horn j)} {u : ℋ (World j)}

namespace Pulse
variable [c.Ready] (h : Pulse s N w u y A) (hw : s.Paved w (bar N))
include h hw

lemma except_match (hz : z < bar N) : Pause s u z :=
  Reeds.pause hw.toCanvas h.toCanvas (h.bend.mono fun b => b.flat) (hw.lower z hz)
    (h.bend.mono fun b t _ i n B => (b.still i n).phase B t)
    fun i n => (h.before i n).mono (fun _ hu => lt_of_le_of_lt hu hz)
      (fun _ hu => lt_of_le_of_lt hu hz)

/-- Other lower ticks remain fully matched. -/
lemma runs (hz : z < bar N) (hne : z ≠ side N) : s.Runs u z :=
  (h.except_match hw hz).runs (hw.lower z hz) (h.bend.mono fun b => b.flat)
    (h.bend.mono fun b t ht => b.amp t (ht ▸ hne))

variable (hn : 4 ≤ N)
include hn

/-- At the side we still have incoming matching, since the core change
of amplitude is purely outgoing. -/
lemma closed : Closed s u (side N) := by
  have low := h.except_match hw (side_lt hn)
  refine ⟨low.playing ?_, ?_, low.works⟩
  · refine ⟨h.toCanvas, ?_, fun z hz => h.runs hw (hz.trans (side_lt hn)) hz.ne, ?_⟩
    · simp only [side]; omega
    · simp [side]
  intro t ht _
  evt [h.bend, h.heard t ht, (hw.lower _ (side_lt hn)).sync t ht] with b heard hs
  intro i n x hx
  rw [(heard i n).incoming h.toScene hx, ← epA_same (b.flat _)]
  exact hs.1.tag h.toScene _ i n hx

/-- Use precisely the horn of the pulse as the response for outgoing matching. -/
lemma response (hp : s.pin = true) : Response s u (side N) .outgoing (packets A) := by
  intro t ht _
  have trace (i) (n : ℋ ℤ) : Trace.OK (s.v.hub i s.b) s.K (packets A t i n) :=
    (h.tip i n).good t ht
  have unit (i) : Labels (j.beam i).o (4*j.w) ⊆ (s.v.hub i s.b).unit := fun _ hx =>
    ⟨(labels_time hx).trans_lt (h.four.2.trans_lt h.sound.narrow_T),
      (labels_iff.mp hx).1⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, trace, ?_⟩
  · refine Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n => ?_
    exact (trace i n).regular.cOn.mono fun q x hx => q x (unit i hx)
  · intro i n x hx
    exact (trace i n).regular.estimates x (hx.mono fun hx => unit i hx)
  · evt [h.bend] with b
    intro i n
    rw [ite_eq_left (by simp [late, hp, side])]
    intro hn x hx
    simp [packets, b.early i n hn]
  · intro a ha
    refine Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n => ?_
    exact ((trace i n).support a ha).mono fun q x hx => q x (unit i hx)
  · evt [h.bend, h.heard t ht, (hw.lower _ (side_lt hn)).sync t ht] with b heard hs
    intro i n x hx
    simp only [Reeds.mismatch, Pi.sub_apply]
    rw [← epA_same (b.flat _), hs.1.tag h.toScene _ i n hx]
    exact ((heard i n).cut h.toScene hx).symm

end Pulse

/-! ## Bookkeeping after transmission

In `shift` we have w → u → d → p: a pulse, a broadcast at the side tick,
then a node preparation at the bar tick. We show:

* `Bend.shifted`: the comparison across the whole chain, given the basic
  change information at each step;
* `Pulse.paved`: d has the required paving to close the chain.
-/

/-- The non-core changes across a side broadcast with fork edits
on either side. -/
structure Broad (N : ℕ) (w d : World j) : Prop where
  chord (z : Tick) : (w z).chord = (d z).chord
  ink (z : Tick) : (w z).ink = (d z).ink
  phase (z : Tick) : (w z).phase = (d z).phase
  notes (z : Tick) (_ : z ≠ side N) : (w z).notes = (d z).notes

section
variable {w u d p : World j} {A : Horn j}

lemma broad (h : Flat w u) (e : Score (side N) u d) (g : Flat d p) : Broad N w p := by
  have step {E : Type} {f : Leaf j → E} (z)
      (a : f (w z) = f (u z)) (b : f (u (side N)) = f (d (side N))) (c : f (d z) = f (p z)) :
      f (w z) = f (p z) := by
    rw [a, ← c]
    by_cases hz : z = side N
    · exact hz ▸ b
    · rw [e.off z hz]
  refine ⟨fun z => step z (h z).chord e.chord (g z).chord,
    fun z => step z (h z).ink e.ink (g z).ink,
    fun z => step z (h z).phase e.phase (g z).phase, ?_⟩
  intro z hz
  rw [(h z).notes, e.off z hz, (g z).notes]

lemma Broad.read (h : Broad N w d) :
    ReadSame (bar N) w d ∧ (w (bar N)).ink = (d (bar N)).ink := by
  refine ⟨⟨fun z _ => h.chord z, fun z _ _ => h.phase z, ?_⟩, h.ink _⟩
  intro z _ hz
  apply h.notes
  rintro rfl
  simp only [bar, side] at hz
  omega

lemma paint_flat (e : Paint z w d) : Flat w d := by
  intro u
  by_cases hu : u = z
  · exact hu ▸ e.same
  · exact .of_eq (e.touch _ hu)

lemma lower_core (e : Score (side N) u d) (f : Touch (bar N) d p)
    (ht : t.tick < bar N) (i) (n) (l) :
    coef t (u.coil i n l) = coef t (p.coil i n l) := by
  rw [e.hold.coil e.fork]
  exact coil_congr (f _ ht.ne) _ _ _

lemma Bend.shifted (hs : Scene v) (hn : 4 ≤ N) (h : Bend N w u A)
    (e : Score (side N) u d) (f : Paint (bar N) d p)
    (heard : ∀ t : Tone, t.tick = side N → ∀ i n, Heard v w u i n t .outgoing (A i n t.k))
    (sends : ∀ t : Tone, t.tick = side N → 0 < t.k →
      v.Sent (packets A t) (d.scroll.A t - u.scroll.A t)) :
    Shifted v N w p A := by
  have flat := paint_flat f
  have b := broad h.flat e flat
  have ext (n) : Panel.Swing N (w.ep n) (p.ep n) := {
    g t _ := by rw [ep_g, ep_g, b.chord]
    d t _ := by rw [ep_d, ep_d, b.ink]
    φ t _ := by rw [ep_φ, ep_φ, b.phase]
    a t _ ht := by rw [ep_a, ep_a, A_eq, A_eq, b.notes _ ht]
  }
  have eqAmp {t : Tone} (ht : t.tick < bar N) (i) (n) :
      (u.cp v i n).a t = (p.cp v i n).a t := by
    funext x l
    rw [cp_a, cp_a, Coil.amp, Coil.amp, lower_core e f.touch ht]
  refine ⟨?_, ?_, ext, ?_, ?_, ?_, h.early⟩
  · intro z hz
    have hs := (ne_of_mem_of_not_mem (side_mem N) hz).symm
    have hb := (ne_of_mem_of_not_mem (bar_mem N) hz).symm
    rw [h.window z hz, e.off z hs, f.touch z hb]
  · exact ⟨b.chord _, b.ink _, b.phase _, b.notes _ (side_lt hn).ne'⟩
  · intro i n
    constructor
    · intro t ht
      rw [cp_g, cp_g, (ext n).g t ht]
      congr 1
      exact snag_same fun l =>
        ((h.still i n).sing l t).trans (lower_core e f.touch ht _ _ _)
    · exact (ext n).d
    · intro t ht
      exact cp_phase_eq fun B =>
        ((h.still i n).phase B t).trans (lower_core e f.touch ht _ _ _)
    · intro t ht ht'
      rw [← eqAmp ht]
      funext x l
      rw [cp_a, cp_a, h.amp t ht']
  · intro i n t ht hk x hx
    have hk' : 0 < t.k := by rw [hk]; decide
    have eq := sent hs (sends t ht hk') i n (band_mono hs.gain hx)
    simpa only [Function.comp_apply, Pi.sub_apply, ep_a, A_eq, (h.flat _).notes,
      (flat _).notes, packets, hk] using eq
  · intro i n t ht hk
    rw [← eqAmp (ht ▸ side_lt hn), ← hk]
    exact fun _ hx => heard t ht i n (beamlet_mono hs.gain hx)
end

lemma below_ne {a z : Tick} (hz : z < bar N) (hne : z ≠ side N) (ha : a ≤ z) :
    a ≠ side N := by
  rintro rfl
  rw [lt_iff_le_not_ge, Tick.le_iff, Tick.le_iff] at hz
  rw [Tick.le_iff] at ha
  simp only [bar, side] at hz ha
  have h : ¬N ≤ z.n := fun h => hz.2 ⟨h, ha.2⟩
  exact hne (Tick.ext (show z.n = N-1 by omega) (le_antisymm hz.1.2 ha.2))

lemma Pulse.paved [c.Ready] (h : Pulse s N w u y A)
    (hw : s.Paved w (bar N)) (hd : Full s d (side N))
    (e : Ev (Score (side N) u d)) : s.Paved d (bar N) := by
  refine pave hw hd.toCanvas rfl ?_ ?_
  · intro z hz
    by_cases hne : z = side N
    · exact hne ▸ hd.runs
    refine h.toFits.runs h.healthy hd.healthy (h.runs hw hz hne) ?_
    intro a ha
    exact e.mono fun q => q.off _ (below_ne hz hne ha)
  · evt [h.bend, e] with b e
    exact (broad b.flat e (fun _ => .of_eq rfl)).read

end Reeds
open Reeds

-- end internal

/-! ## API of operations on states -/
public section
open Control
variable {c : Source.Config} [c.Ready] {j : Job c}
variable {s : Track j} {z : Tick} {t : Tone} {w d : ℋ (World j)}

namespace Track

/-- Prepare the nodes. Now they are open, with regular mean residual. -/
theorem Paved.set_nodes (h : s.Paved w z) :
    ∃ d : ℋ (World j), Ev (Paint z w d) ∧ s.Prepared d z := /-impl-/ by
  obtain ⟨d, hd, e⟩ := one h
    (fun i _ p => Coil.prepare (s.v.hub i s.b) s.K.val p z)
    (Ev.all fun _ _ _ => Clip.edit (mem_singleton z))
  have both (i) (n : ℋ ℤ) :
      Coil.Open (s.v.hub i s.b) s.K (d.coil i n) z ∧
      Coil.RegularMean (s.v.hub i s.b) s.K (d.coil i n) z := by
    by_cases hn : Ev (active s z n)
    · have eq := (e.and hn).mono fun ⟨e, hn⟩ => e.play i n hn
      evrw [eq]
      exact (before h.toSession i n).prepare_spec (h.hub i) h.step_pos
        (background h.toSession i n)
    · have hw := early (i := i) hd.toSession (Ev.not_iff.mpr hn)
      exact ⟨works_open hw, regular hw⟩
  exact ⟨d, e.mono (fun q => q.paint), ⟨hd, fun i n => (both i n).1⟩, fun i n => (both i n).2⟩

/-- After a change in the macro solution (leaving forks alone),
rephase the nodes. (`Touch` is an edit at the tick.) -/
theorem Tunic.rephase (h : s.Tunic w z) (hd : s.Paved d z)
    (he : Ev (Touch z w d)) (hc : Ev ((w z).fork = (d z).fork)) :
    ∃ u : ℋ (World j), Ev (Paint z d u) ∧ s.Tunic u z ∧
      Ev (∀ i n (t : Tone), t.tick = z →
        EqOn (u.snag s.v i n t) (w.snag s.v i n t) (s.v.room i)) := /-impl-/ by
  obtain ⟨u, hu, e⟩ := one hd
    (fun i _ p => Coil.rephase (s.v.hub i s.b) s.K.val p z)
    (Ev.all fun _ _ _ => Clip.edit (mem_singleton z))
  refine ⟨u, e.mono (fun q => q.paint), ⟨hu, ?_⟩, ?_⟩
  · intro i n
    by_cases hn : Ev (active s z n)
    · have eq := (e.and hn).mono fun ⟨e, hn⟩ => e.play i n hn
      evrw [eq]
      refine (h.node i n).rephase_spec (h.hub i) h.step_pos ?_ ?_ ?_
      · exact fun l t ht => coil_agrees (he.mono fun q => q _ ht.ne) _ _ _ _
      · intro l t ht
        unfold Coil.Agrees
        evt [hc]
        rw [coil_front, coil_front, ht, hc]
        exact fun _ _ => rfl
      · exact background hd.toSession i n
    · exact works_open (early hu.toSession (Ev.not_iff.mpr hn))
  · evt [e, hc]
    intro i n t ht x _
    apply congrFun
    apply snag_same
    intro l
    trans coef t (d.coil i n (.front .outer (.sing l)))
    · by_cases hn : active s z n
      · rw [e.play i n hn]
        simp [Coil.rephase, editFace_hit ht]
      · rw [e.skip i n hn]
    · rw [coil_front, coil_front, ht, hc]

/-- Finish with amplitudes, matching, and the new column. -/
theorem Lit.complete (h : s.Lit w z) (hc : s.CanEnd w z)
    (he : Ev ((w z).notes = 0)) :
    ∃ d : ℋ (World j), Ev (Touch z w d) ∧ s.Healthy d ∧ s.Runs d z := /-impl-/ by
  obtain ⟨p, hp, e₁, ha⟩ := h.toFits.fill h.routed h.step_pos
    (fun t ht => (h.lower _ ht).incident t rfl) he
  have hp' : Playing s p z := ⟨h.score hp e₁, ha⟩
  obtain ⟨q, e₂, hq, hi⟩ := hp'.tune
  have eq : Ev (Touch z w q) := by
    evt [e₁, e₂]
    exact e₁.hold.touch.trans e₂.touch
  obtain ⟨r, e₃, hr, _⟩ := hq.finish hi (hc.edit eq)
  obtain ⟨_, response⟩ := response hr.toShell .outgoing
  obtain ⟨d, e₄, hd, _⟩ := hr.send response
  refine ⟨d, ?_, hd.healthy, hd.runs⟩
  evt [eq, e₃, e₄]
  exact (eq.trans e₃.touch).trans e₄.off

namespace Funded

variable (hf : s.Funded)
include hf

/-- Second-harmonic-free finish. -/
theorem second (h1 : j.order = 1)
    (h : s.Lit w ⟨2, false⟩) (ho : s.Opening w) (he : Ev ((w ⟨2, false⟩).notes = 0)) :
    ∃ d : ℋ (World j),
      Ev (Touch ⟨2, false⟩ w d) ∧ s.Healthy d ∧ s.Runs d ⟨2, false⟩ ∧ s.Halt d := /-impl-/ by
  -- This time, exterior plays with zero notes...
  have h' : Playing s w ⟨2, false⟩ := by
    refine ⟨h, fun t => hf.second_ext h1 h.toCanvas ho he, ?_⟩
    intro t ht
    apply h.toFits.incident_mute h.healthy
    · evt [he]
      rw [A_eq, ht, he]
      rfl
    · right
      have ht' : t.n = 2 := congrArg Tick.n ht
      rw [hf.inject, h1]
      change ¬Tone.Admits 1 t.k
      have := t.admits
      unfold Tone.Admits at this ⊢
      omega
  -- ...and nodes with zero amplitudes.
  obtain ⟨p, e₁, hp, hh⟩ := h'.clip hf h1 ho
  have he₁ : Ev ((p ⟨2, false⟩).notes = 0) := by
    evt [e₁, he]
    exact e₁.same.notes.symm.trans he
  have ho₁ : s.Opening p := by
    apply ho.replace
    intro t ht
    exact e₁.mono fun q => q.touch t
      (lt_of_le_of_lt ht (by rw [hf.inject, h1]; decide) : t < ⟨2, false⟩).ne
  -- Circularity also keeps them zero through the finish.
  obtain ⟨d, e₂, hd, fin⟩ := hp.finish (silent h.toFits hh he₁ .incoming)
    (fun _ _ => Or.inl hf.width_zero)
  have halt : s.Halt d := by
    intro i n
    have eq := fin.mono fun q => q i n (second_active _ _)
    evrw [eq]
    exact (hp.node i n).finish_second (h.hub i) hf.width_zero (hp.mean i n)
      (hf.round h1 ho₁ i n) (hh i n)
  refine ⟨d, ?_, hd.healthy, hd.runs_both (silent h.toFits halt ?_ .outgoing), halt⟩
  · evt [e₁, e₂]
    exact e₁.touch.trans e₂.touch
  · evt [e₂, he₁]
    exact e₂.same.notes.symm.trans he₁

variable {N : ℕ} (hn : 4 ≤ N) (he : Even N) {y : ℋ (Signal j)} (hy : Fine s.K y)
include hn he hy

/-- Resonant edit in the feedback case. Changes come with the comparison
information `Shift` for the controller equation. -/
theorem shift (h1 : j.order = 1)
    (hw : s.Prepared w ⟨N, true⟩) (ho : s.Opening w) (hh : s.Halt w) :
    ∃ (d : ℋ (World j)) (A : ℋ (Horn j)), s.Prepared d ⟨N, true⟩ ∧ s.Shift N w d y A := /-impl-/ by
  obtain ⟨u, A, h⟩ := Reeds.inject hf hn he hy h1 hw.toTunic ho hh
  obtain ⟨d, e, hd, sends⟩ :=
    (h.closed hw.toPaved hn).send (h.response hw.toPaved hn hf.active)
  obtain ⟨p, f, hp⟩ := Paved.set_nodes (h.paved hw.toPaved hd e)
  refine ⟨p, A, hp, ?_, h.burst, ?_⟩
  · have sent : Ev (∀ t : Tone, t.tick = side N → 0 < t.k →
        s.v.Sent (packets A t) (d.scroll.A t - u.scroll.A t)) := by
      refine ev_tones fun t ht => Ev.imp_iff.mpr fun hk => ?_
      exact sends t ht (Ev.const_iff.mp hk)
    evt [h.bend, e, f, ev_tones h.heard, sent] with b e f heard sent
    exact b.shifted hf.toScene hn e f heard sent
  · intro q g hq i n hn
    apply h.jump i n hn _ (hq.node i n)
    intro l t ht
    unfold Coil.Agrees
    evt [e, f, g]
    rw [lower_core e (f.touch.trans g) ht]
    exact fun _ _ => rfl

omit he

/-- Resonant edit in the quiet-start case: incoming phase change prescribed,
mean solution still in place. -/
theorem toggle (hq : j.order ≠ 1)
    (hw : s.Sounded w ⟨N, true⟩) (ho : s.Opening w)
    (ht : t.tick = ⟨N, true⟩) (hk : t.k = 0) :
    ∃ d : ℋ (World j), s.Sounded d ⟨N, true⟩ ∧ Ev (Toggled s.v w d t y) := /-impl-/ by
  have hb : (Tick.mk (N-4) true) ∈ window N := ⟨le_rfl, (bar_mem N).1⟩
  obtain ⟨d, hd, e⟩ := late_run hw.toSession
    (fun i n p => Test.toggle (s.v.hub i s.b) p (y i n) N)
    (Ev.all fun _ _ _ => Clip.trans (Clip.edit hb) (Clip.edit (bar_mem N)))
  have eq : Ev (∀ i n, d.coil i n =
      Test.toggle (s.v.hub i s.b) (w.coil i n) (y i n) N) := by
    evt [e, hy.late] with e late
    intro i n
    rcases le_or_gt 0 n with hn|hn
    · exact e.late hf.active i hn
    · rw [e.early hf.active i hn, late i n hn, toggle_zero]
  have hs : s.Shell d (bar N) := by
    refine ⟨hd, fun i n => ?_⟩
    have qi := eq.mono fun q => q i n
    evrw [qi]
    have h3 : (Tick.mk 3 false) < s.e := by
      rw [hf.inject]
      exact lt_of_lt_of_le (b := ⟨8, false⟩) (by decide) ⟨(hf.carve hq).1, le_rfl⟩
    exact Test.toggle_spec (hw.node i n) (hf.hub i)
      (fun l t ht => (ho.starts i n).lower l t (ht.trans_lt h3)) hn (fine_regular hy _ i n)
  refine ⟨d, still_sounded hw hs rfl (e.mono (fun q => q.same)) ?_ ?_, ?_⟩
  · evt [eq, e]
    intro u hu
    apply e.faces
    intro t ht i n l
    rw [eq]
    have hne : t.tick ≠ ⟨N, true⟩ := ht ▸ hu.ne
    rw [Test.toggle, editFace_fr, editFace_fr]
    simp [hne]
  · evt [eq]
    intro t _ i n
    apply snag_same
    intro l
    rw [eq]
    rw [Test.toggle, editFace_fr, editFace_fr]
    simp
  · evt [eq, e]
    exact ⟨(by rw [show t.n = N from congrArg Tick.n ht]; exact e.off),
      e.same, toggle_in hf.toFits ht hk eq⟩

end Funded
end Track
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
