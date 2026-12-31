module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Studio
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Overlap

-- internal

/-!
# Operations on working states

For the recurrence.

* Preservation of states under edits, to leapfrog phase, corner
  and exterior wave solves: `Studio` for `Touch`, `Paint`, `Hold`
  and the states, `NotesAPI` for `Score` and `Singing`.
  Edits at the current tick; the more general `Sounded.replace`
  can also handle some resonance edits.
* Completion criterion after solving the corner and exterior
  wave problems: just check amplitude cuts.
* Amplitude values on cuts are good for solving with (including
  corrections for discrepancies). Wrappers for cut estimates
  and gate-to-cut implication in `Overlap` (hidden dependency).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
public section
noncomputable section

open Veil ER Rows Job.Venue
open Corner hiding Pt

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}

open World
variable {s : Track j} {z : Tick} {t : Tone} {w d : ℋ (World j)}
attribute [local instance] branchFinite -- internal

namespace World

variable {w d u : World j}
section
omit [c.Ready]

lemma Touch.refl (z : Tick) (w : World j) : Touch z w w := fun _ _ => rfl

lemma Touch.trans (h : Touch z w d) (g : Touch z d u) : Touch z w u :=
  fun t ht => (h t ht).trans (g t ht)

lemma Paint.hold (h : Paint z w d) : Hold z w d := ⟨h.touch, h.same.chord, h.same.ink⟩

lemma Score.hold (h : Score z w d) : Hold z w d := ⟨h.off, h.chord, h.ink⟩

lemma Hold.coil (h : Hold z w d) (hf : (w z).fork = (d z).fork)
    (i : j.Id) (n : ℤ) : w.coil i n = d.coil i n := /-impl-/ by
  funext l
  ext t : 1
  have hc := h.touch.same h.chord t.tick
  have hi := h.touch.same h.ink t.tick
  have he := h.touch.same hf t.tick
  match l with
  | .bg (.bulk _) => funext x; rw [bg_bulk, bg_bulk, ep_g, ep_g, hc]
  | .bg (.port _) => funext x; rw [bg_port, bg_port, ep_d, ep_d, hi]
  | .front _ _ => rw [coil_front, coil_front, he]

end

/-- A full amplitude match passes to the cuts. -/
lemma AmpSync.tag (hs : Scene v) (h : AmpSync v w t) (B : Branch) :
    Tag.Along (w.epA v t B) (w.cpA v t B) := /-impl-/
  h.cut hs B

end World

namespace Track
open scoped EvRW

/-- No effect on lower solves; if entirely primal, stay so during a primal step. -/
lemma Session.edit (h : s.Session w z) (hd : s.Healthy d) (he : Ev (Touch z w d)) :
    s.Session d z := /-impl-/ by
  refine ⟨⟨h.toFits, hd⟩, h.step_pos, fun u hu => ?_, fun hp hz => ?_⟩
  · exact h.runs h.healthy hd (h.lower _ hu) fun t ht =>
      he.mono fun e => e t (ht.trans_lt hu).ne
  · have hw := h.primal hp hz
    evt [he, hw]; funext u
    by_cases hm : u.δ = true
    · rw [World.primal, ite_eq_left hm, ← he u (by rintro rfl; simp [hz] at hm)]
      exact (var_zero hw hm).symm
    · exact ite_eq_right hm

/-- Current notes, phase and forks don't affect current port computations
(phase/notes because of the lag in the port inputs). -/
lemma Paved.edit (h : s.Paved w z) (hd : s.Healthy d) (he : Ev (Hold z w d)) :
    s.Paved d z := /-impl-/ by
  have hc : Ev (∀ t, (w t).chord = (d t).chord) :=
    he.mono fun e => e.touch.same e.chord
  refine ⟨h.toSession.edit hd (he.mono fun e => e.touch), ?_,
    h.dug.congr (fun t _ => hc.mono fun e => (e t).symm)⟩
  evt [he, hc, h.reads, h.healthy.shape, hd.shape, h.force.smooth] with he hc hr hw hd hs
  refine hr.replace hw hd h.toScene hs
    ⟨fun t _ => hc t, ?_, ?_⟩ he.ink
  · intro t _ hl; rw [he.touch _ (by rintro rfl; omega)]
  · intro t _ hl; rw [he.touch _ (by rintro rfl; omega)]

omit [c.Ready] in
lemma Paved.routed (h : s.Paved w z) : Routed s w z := /-impl-/
  ⟨h.healthy,
    fun _ hu => hu.eq_or_lt.elim (fun e => e.symm ▸ h.reads) (fun hl => (h.lower _ hl).reads),
    fun _ hu => hu.eq_or_lt.elim (fun e => e.symm ▸ h.dug) (fun hl => (h.lower _ hl).dug)⟩

/-- As long as we fix forks as well, nodes stay open (same coils). -/
lemma Tunic.edit (h : s.Tunic w z) (hd : s.Healthy d) (he : Ev (Hold z w d))
    (hf : Ev ((w z).fork = (d z).fork)) :
    s.Tunic d z := /-impl-/ by
  refine { h.toPaved.edit hd he with node := fun i n => ?_ }
  refine (h.node i n).replace (h.hub i) (fun x => le_of_lt (a := x) (b := z))
    (fun _ _ => le_trans) (fun _ _ => lt_of_le_of_lt) (fun _ _ _ => ?_)
  unfold Coil.Agrees
  evt [he, hf]
  rw [he.coil hf]
  exact fun _ _ => rfl

omit [c.Ready] in
lemma CanEnd.edit (h : s.CanEnd w z) (he : Ev (Touch z w d)) : s.CanEnd d z := /-impl-/ by
  intro i n
  rcases h i n with g | g
  · exact .inl g
  right
  intro t ht hδ l
  have hg := g t ht hδ l
  evt [he, hg]
  change Vanishes _ (d.coil _ _ (.front .inner (.amp l))) _
  intro x hx
  rw [coil_front, ← he _ ht.ne]
  exact hg _ hx

/-- Preservation of mean equations when lower regular-chart data,
current chord, ink and snag are unchanged. We don't have to track
the inner solution. Use `Weft.restore`, with force zero and
macro action zero. -/
lemma Sounded.replace (h : s.Sounded w z) (hd : s.Tunic d z)
    (hl : Ev (∀ u < z, Parallel w d u ∧
      ∀ i n, (w u).fork i n .outer = (d u).fork i n .outer))
    (he : Ev ((w z).chord = (d z).chord ∧ (w z).ink = (d z).ink))
    (hs : Ev (∀ (t : Tone), t.tick = z → ∀ i n, w.snag s.v i n t = d.snag s.v i n t)) :
    s.Sounded d z := /-impl-/ by
  apply hd.sounded
  rintro t rfl hk
  have hb := h.bass hk
  have hn := h.new_tick.ne'
  evt [hl, he, hs, hb, h.weft, hd.weft] with hl he hs hb hw hd
  refine hw.restore hk hn hd hb hl (fun i n x _ => congrFun (hs _ rfl i n).symm x) ?_
  intro x _
  have a : w.extPanel.g t = d.extPanel.g t := congrArg Chord.metric he.1
  have b : w.extPanel.d t = d.extPanel.d t := he.2
  rw [a, b, sub_self, sub_self]
  exact Panel.rate_zero _ _

lemma Sounded.edit (h : s.Sounded w z) (hd : s.Tunic d z) (he : Ev (Hold z w d))
    (hs : Ev (∀ (t : Tone), t.tick = z → ∀ i n, w.snag s.v i n t = d.snag s.v i n t)) :
    s.Sounded d z := /-impl-/
  h.replace hd (he.mono fun e => e.touch.stored) (he.mono fun e => ⟨e.chord, e.ink⟩) hs

/-- For node amplitude or column edits. -/
lemma Lit.paint (h : s.Lit w z) (hd : s.Tunic d z) (he : Ev (Paint z w d))
    (hs : Ev (∀ (t : Tone), t.tick = z → ∀ i n, w.snag s.v i n t = d.snag s.v i n t))
    (hp : Ev (∀ (t : Tone), t.tick = z → ∀ i n, (w.cp s.v i n).φ t = (d.cp s.v i n).φ t)) :
    s.Lit d z := /-impl-/ by
  have e := he.mono (q := Hold z w d) (fun e => e.hold)
  exact h.relight (h.toSounded.edit hd e hs) e (he.mono fun g => g.same.phase) hp

/-- Preserve mean and phase solves during note edits. -/
lemma Lit.score (h : s.Lit w z) (hd : s.Healthy d) (he : Ev (Score z w d)) :
    s.Lit d z := /-impl-/ by
  have eh : Ev (Hold z w d) := he.mono fun e => e.hold
  have ht := h.toTunic.edit hd eh (he.mono fun e => e.fork)
  refine h.relight (h.toSounded.edit ht eh ?_) eh (he.mono fun e => e.phase) ?_
  · evt [he]; rintro t rfl i n; rw [snag_eq, snag_eq, he.fork]
  · evt [he]; rintro t rfl i n; rw [cp_pitch, cp_pitch, he.fork]

omit [c.Ready] in
/-- Preserve the exterior fast equations and incidence during fork edits. -/
lemma Singing.paint (h : s.Singing w z) (he : Ev (Paint z w d)) : s.Singing d z := /-impl-/ by
  have hs := he.mono fun e => e.touch.scroll_eq e.same.chord e.same.phase e.same.notes
  have hi : Ev (w.ink = d.ink) := he.mono fun e => funext (e.touch.same e.same.ink)
  constructor
  · intro t ht hk
    have hw := h.wave t ht hk
    evt [hw, hs, hi]
    unfold World.Wave World.pen
    rw [← hs, ← hi]
    exact hw
  · intro t ht
    unfold World.Incident
    evrw [← hs]
    exact h.incident t ht

/-- Amplitude cuts suffice. This includes matching away from the band as well. -/
lemma Shell.amp_sync (h : s.Shell w z)
    (hl : ∀ u < z, s.Runs w u)
    (hw : ∀ t : Tone, t.tick = z → t.k ≠ 0 → Ev (World.Wave s.v w t))
    (hc : ∀ t : Tone, t.tick = z → 0 < t.k → ∀ B,
      Ev (Tag.Along (w.epA s.v t B) (w.cpA s.v t B)))
    (t : Tone) (ht : t.tick = z) :
    Ev (AmpSync s.v w t) := /-impl-/ by
  subst z
  have hj := h.joined hl
  have g : Ev (∀ u : Tone, u.tick = t.tick → 0 < u.k → ∀ B,
      Tag.Along (w.epA s.v u B) (w.cpA s.v u B)) :=
    ev_tones fun u hu => Ev.imp_iff.mpr fun hk =>
      Ev.forall_finite.mpr (hc u hu (Ev.const_iff.mp hk))
  have ha : Ev (t.k ≠ 0 → World.Wave s.v w t) :=
    Ev.imp_iff.mpr fun hk => hw t rfl (Ev.const_iff.mp hk)
  evt [h.chart, hj, g, ha] with hw hj g ha
  exact hw.amp_sync hj ha g

/-- Completion criterion. -/
lemma Lit.runs (h : s.Lit w z) (ha : s.Singing w z)
    (hn : ∀ (i : j.Id) (n : ℋ ℤ), Coil.Works (s.v.hub i s.b) s.K (w.coil i n) z)
    (hc : ∀ t : Tone, t.tick = z → 0 < t.k → ∀ B,
      Ev (Tag.Along (w.epA s.v t B) (w.cpA s.v t B))) :
    s.Runs w z := /-impl-/ by
  refine ⟨h.reads, h.dug, h.eik, fun t ht => ?_, ha.incident, ?_, hn⟩
  · by_cases hk : t.k = 0
    · exact h.wave t ht hk
    exact ha.wave t ht hk
  · intro t ht
    exact Ev.and_iff.mpr ⟨h.amp_sync h.lower ha.wave hc t ht, h.phaseSync t ht⟩

lemma Canvas.cut_ext (h : s.Canvas w) (t : Tone) (B : Branch) :
    Tag.Good s.K (s.pin && t.δ) (w.epA s.v t B) ∧ Tag.Tight s.v s.b (w.epA s.v t B) := /-impl-/
  h.epA_tag _ _

lemma Shell.cut_node (h : s.Shell w z) (ht : t.tick ≤ z) (B : Branch) :
    Tag.Good s.K (s.pin && t.δ) (w.cpA s.v t B) ∧ Tag.Tight s.v s.b (w.cpA s.v t B) := /-impl-/
  ⟨h.cpA_good ht B, h.cpA_tight ht B⟩

end Track

namespace Tag

omit [c.Ready]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℋ (Tag j E)}

lemma Good.sub {K : Scale} {late : Bool} (hp : Good K late p) (hq : Good K late q) :
    Good K late (p - q) := /-impl-/ by
  refine ⟨?_, fun i n x hx => (hp.bound i n x hx).sub (hq.bound i n x hx), ?_⟩
  · evt [hp.smooth, hq.smooth] with hp hq
    exact fun i n x hx => (hp i n _ hx).sub (hq i n _ hx)
  · evt [hp.beat, hq.beat] with hp hq
    intro i n
    have a := hp i n
    have b := hq i n
    split
    · next h =>
      rw [ite_eq_left h] at a b
      intro hn x hx
      simp [a hn hx, b hn hx]
    · next h =>
      rw [ite_eq_right h] at a b
      intro x hx
      simp [a hx, b hx]

omit [NormedSpace ℝ E] in
lemma Tight.sub {b : ℝ} (hp : Tight v b p) (hq : Tight v b q) :
    Tight v b (p - q) := /-impl-/ by
  intro a ha
  specialize hp a ha
  specialize hq a ha
  evt [hp, hq]
  intro i n x hx hn
  by_cases h : p i n x = 0
  · exact hq i n x hx (fun h' => hn (by simp [h, h']))
  exact hp i n x hx h

end Tag

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
