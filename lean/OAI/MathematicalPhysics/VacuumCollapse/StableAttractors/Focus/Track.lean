module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Progress
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.RunwayAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SpectrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.RecipeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Overlap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.MacroForce -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusCatchAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailCapGlue -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.PortsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.CodesAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Locality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BookAPI

-- internal

/-!
# Focused recurrence step ([V] K2–7)

Public results (end of file):

* Advance the primal (`Funded.advance`).
* Advance a pin (`Funded.pinStep`). Includes phase-sensitive
  feedback; see `Funded.feedback` here.
* Also a step for probing, and matching criterion at launch.

See `Studio` for working states. In particular:

* We use this step repeatedly in [V] K4 and K7 roles. It's
  the launch (elsewhere, `ProgressAPI`) that handles going through
  injection itself. For the pin steps here we're already at
  variation order at least four.
* `RunwayAPI` supplies node preparation and the fast solves;
  `SpectrumAPI` the bridge theorem for shifts in Train. Here we
  do the macro and phase solves and closure, and put the
  recurrence step together.

Conventions in this file: `z` the tick we're working at,
`t` typically its mean tone (when it exists), `hk` the mean
harmonic proof. `w` starting data; `d` new data; `u` etc. as
needed in between; `wu`, `ud` etc. edit hypotheses tracking
changes. We use literal edits with frames:

* `Walk` before finishing — just this tick, and keep the note
  field.
* `Bend` instead for pins — also allows changing earlier
  variation ticks, but only by going back up to four powers.
* Even finer control, e.g., `Pitch` for exterior-phase-only edits.
* Finishing the step (including fast solves) can touch notes too.

In particular this tracks that if this step starts with no notes
at this tick, we still have none there right up until finishing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Track

set_option autoImplicit false

-- begin internal

noncomputable section

open Veil ER Set Filter Topology Rows Job.Venue
open Corner hiding Pt

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue} {i : j.Id}

open Control World
variable {s : Track j} {z : Tick} {t : Tone} {w d : ℋ (World j)}

open scoped EvRW

/-! ## States and edits

At tick z we start with a session (lower ticks complete); see
`Studio`. First set the macro chord and ports ("ink"), entering
a paved state. We use also the following frame, from tick start
right up through solving for the phase. -/

/-- Edit at one tick, preserving the exterior notes. -/
structure Walk (z : Tick) (w d : ℋ (World j)) : Prop where
  touch : Ev (Touch z w d)
  notes : Ev ((w z).notes = (d z).notes)

section
omit [c.Ready]

lemma touch_trans {u : ℋ (World j)}
    (h : Ev (Touch z w d)) (g : Ev (Touch z d u)) : Ev (Touch z w u) := by
  evt [h, g]; exact h.trans g

lemma Walk.trans {u : ℋ (World j)} (h : Walk z w d) (g : Walk z d u) : Walk z w u :=
  ⟨touch_trans h.touch g.touch, by evt [h.notes, g.notes] with a b; exact a.trans b⟩

lemma Walk.paint (h : Ev (Paint z w d)) : Walk z w d :=
  ⟨h.mono (·.touch), h.mono (·.same.notes)⟩

end

lemma Session.write (h : s.Session w z) (x : ℋ (Leaf j)) (hx : s.Safe z x) :
    ∃ d : ℋ (World j), s.Session d z ∧ Ev (Touch z w d) ∧ Ev (d z = x) := by
  let d : ℋ (World j) := Function.update w z x
  have ht : Ev (Touch z w d) := Ev.all fun _ hu => (Function.update_of_ne hu _ _).symm
  have he : Ev (d z = x) := Ev.all (Function.update_self ..)
  refine ⟨d, h.edit (h.healthy.change h.new_tick.ne' (ht.mono fun e _ hu => (e _ hu).symm) ?_) ht,
    ht, he⟩
  evrw [he]; exact hx

/-- Loading the ports. From `Healthy`: even if ink doesn't match
reads yet, what we get by computing the reads is suitable. -/
lemma Canvas.ink (h : s.Canvas w) (z : Tick) :
    Ink.Suitable j s.K s.pin z (w.scroll.codes j s.r z) := by
  have hf : Ev (s.pin = false → s.r = Target.zero) :=
    Ev.imp_iff.mpr (fun hp => h.untargeted (Ev.const_iff.mp hp))
  refine ⟨⟨?_, (h.healthy.packed h.margin).codes_bound h.ground h.sound h.force z⟩, ?_, ?_⟩
  · evt [h.healthy.neat, h.force.smooth] with hw reg
    intro x hx
    have hs : j.D.Sound := h.ground.deck.nest.sturdy.choose_spec.toSound
    exact hw.codes_smooth h.ground h.sound reg z _
      (le_trans (show Cyl.rad x ≤ 0.4 from hs.bounded hx.1) (by norm_num))
  · evt [h.healthy.neat, h.force.smooth] with hw reg
    exact hw.codes_odd h.ground h.sound reg
  · evt [h.healthy.neat, h.force.smooth, h.force.past, h.healthy.rhythm, hf] with hw reg hp hr hf
    exact hw.codes_rhythm h.ground h.sound reg hp hr hf z

/-- Prescribe a chord, fix ports from readings, change nothing else. -/
lemma Session.pave (h : s.Session w z)
    {g : ℋ (Chord c)} (hg : Chord.Suitable j s.K s.pin z g)
    (hd : ∀ d : ℋ (World j), (∀ t < z, Ev ((d t).chord = (w t).chord)) →
      Ev ((d z).chord = g) → Dug s.K d z) :
    ∃ d : ℋ (World j), Walk z w d ∧ s.Paved d z ∧
      Ev ((w z).fork = (d z).fork) ∧ Ev ((d z).chord = g) := by
  let atInk (a : ℋ Ink) : ℋ (Leaf j) :=
    (g, a, (w z).phase, (w z).notes, (w z).fork)
  have hz := h.healthy.safe z
  have hx {a : ℋ Ink} (ha : Ink.Suitable j s.K s.pin z a) : s.Safe z (atInk a) :=
    ⟨hg, ha, hz.phase, hz.notes, hz.echo⟩
  -- First load just the new chord; this lets us do the readings.
  obtain ⟨u, hu, wu, uz⟩ := h.write _ (hx hz.ink)
  obtain ⟨d, hd', wd, dz⟩ := h.write _ (hx (hu.ink z))
  have dg : Ev ((d z).chord = g) := dz.mono (congrArg Leaf.chord)
  have dug := hd d (fun _ ht => wd.mono fun e => congrArg Leaf.chord (e _ ht.ne).symm) dg
  refine ⟨d, ⟨wd, dz.mono fun e => (congrArg Leaf.notes e).symm⟩, ⟨hd', ?_, dug⟩,
    dz.mono fun e => (congrArg Leaf.fork e).symm, dg⟩
  -- Reads: the scroll did not change from u to d.
  evt [wu, wd, uz, dz]
  have ud : Touch z u d := fun _ ht => (wu _ ht).symm.trans (wd _ ht)
  have eq : u.scroll = d.scroll := by
    apply ud.scroll_eq <;> rw [uz, dz] <;> rfl
  rw [Reads, ← eq]
  exact congrArg Leaf.ink dz

/-- Every new tick can be prepared. -/
lemma Session.prepare (h : s.Session w z) :
    ∃ d : ℋ (World j), Walk z w d ∧ s.Prepared d z := by
  obtain ⟨g, hg, -, hd⟩ := h.healthy.provision h.ground h.new_tick (fun t ht => (h.lower _ ht).dug)
  obtain ⟨u, wu, hu, -, -⟩ := h.pave hg hd
  obtain ⟨d, ud, hd⟩ := hu.set_nodes
  exact ⟨d, wu.trans (Walk.paint ud), hd⟩

/-! ## Macro residual

We have a *regular* field — interpreted from each regular chart —
which should be canceled by a macro solution. Its pullback convention
is the one in `Message`. -/

/-- Gluing the regular residual through the entire venue. -/
lemma Prepared.glue (h : s.Prepared w t.tick) (hk : t.k = 0) :
    ∃ q : ℋ TenF, Ev (Glue s.v (w.extPanel.force j t)
      (fun i n => (w.cp s.v i n).force j t) q) ∧
      ∀ x : ℋ Pt, Ev (x ∈ j.arena) → Land j x → UnitSym s.K.g q x := by
  refine Glue.extend h.toScene ?_ ?_ ?_ fun i n => h.force_swells i n (h.regular i n) rfl hk
  · evt [h.healthy.shape] with hw
    intro x hx
    exact (hw.ext_deck h.toScene hx t.tick).toSmooth.force h.ground hx.1 le_rfl
  · evt [h.chart, h.joined] with hc hj
    exact fun _ _ => hc.force_meet hj h.new_tick.ne' hk
  · intro x hx hl
    have p := h.healthy.tame hx (hl.plain h.ground) h.ground t.tick
    exact p.force (hl.factor_inv h.ground) le_rfl

/-- Produce a macro force in the format for restoration. At this
step the tail estimates come from `macro_force`;
the regular residual gluing is on the arena. -/
lemma Prepared.message (h : s.Prepared w z) (ht : t.tick = z) (hk : t.k = 0)
    {late : Bool} (hl : (s.pin && z.δ) = late) :
    ∃ f : ℋ TenF, MacroForce j s.K late f ∧ Ev (Message s.v w t f) := by
  subst z; subst late
  obtain ⟨q, hq, hu⟩ := h.glue hk
  have hs := h.toScene
  have hw := h.healthy.shape
  suffices force : ∃ f : ℋ TenF, MacroForce j s.K (s.pin && t.δ) f ∧
      Ev (EqOn (pullTen j.base.phi f) q j.arena) by
    obtain ⟨f, hf, he⟩ := force
    refine ⟨f, hf, ?_⟩
    evt [he, hq]
    refine ⟨?_, fun x hx => (he hx.1).trans (hq.exterior hx),
      fun i n x hx => (he (hs.hall_echo (room_hall hx) n)).trans (hq.room _ _ hx)⟩
    intro x hx
    exact (hq.smooth _ (interior_subset hx)).continuousAt.congr
      (Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx) he.symm)
  refine h.macro_force h.healthy t hk h.routed.dug h.routed.reads
    (fun a ha => (h.lower _ ha).wave _ rfl) q (hq.mono (·.smooth))
    ?_ ?_ hu (hq.mono (·.exterior))
  -- Periodic.
  · intro hl
    evt [hq, hw]
    refine hq.periodic hs ?_ fun i n x _ => Panel.force_eq (hw.wave_echo hl)
    intro x hx n
    simp only [Panel.force, hs.ground.echo_factor, (hw.exterior_echo hs hx hl n).1]
  -- Through the seam.
  · intro hl
    have hs' := h.seams (Bool.and_eq_true_iff.mp hl).1
    evt [hq, hw]
    exact hq.past hs hs'
      (fun _ hx hy => force_zero_of_wave j (hw.exterior_early hs hx hl hs' hy).1)
      (fun _ _ hn _ hx => force_zero_of_wave j (hw.wave_early hs hs' hl hn (room_hall hx)))

/-! ## Restore a macro residual

A `Restoration` is external, in ordinary (non oscillatory) fields,
with suitable estimates. Here we apply it back into the focused
expansion. Across this top-tick edit the macro port increments are
exact: they only see the ordinary slow correction.
-/

omit [c.Ready] in
lemma metric_edit {w d : World j} {r : Aug.Run c ℝ} {μ : Source.Profile}
    (hc : (d t.tick).chord - (w t.tick).chord = (j.base.linPull r, r.slots, μ)) :
    d.extPanel.g t - w.extPanel.g t = j.base.linPull r :=
  congrArg Chord.metric hc

/-- Linearized macro action of the regular increment. Use the
diagonal law of **codes**; it only needs lower matches and the
regular metric and slot increments. Thus the action recovers the
pullback of the restoration's forcing throughout the arena. -/
lemma action_edit (hs : Scene v) {w d : World j} {p : Target} (hp : COn ⊤ p.fields univ)
    {r : Aug.Run c ℝ} {f : TenF} {μ : Source.Profile}
    (hw : Scroll.Neat v w.scroll) (hd : Scroll.Neat v d.scroll)
    (hz : t.tick ≠ 0)
    (wa : Reads p w t.tick) (da : Reads p d t.tick)
    (he : Touch t.tick w d)
    (hl : j.base.Lin univ (0, μ, f) r)
    (hr : COn ⊤ r.g (j.base.phi '' j.arena) ∧ COn ⊤ r.slots univ)
    (hc : (d t.tick).chord - (w t.tick).chord = (j.base.linPull r, r.slots, μ))
    (x : Pt) (hx : x ∈ j.arena) :
    j.action x (d.extPanel.g t - w.extPanel.g t)
      (d.extPanel.d t - w.extPanel.d t) = pullTen j.base.phi f x := by
  have hx' : x ∈ j.base.D := hx.1
  have hg := metric_edit hc
  have low (u : Tick) (hu : u.n + 4 ≤ t.tick.n) : u ≠ t.tick := by
    rintro rfl; omega
  have dp : (d.extPanel.d t - w.extPanel.d t) x =
      j.base.lin (fun q => Ports.mk (q.ice.data x) 0) 0 r := by
    change d.ink t.tick x - w.ink t.tick x = _
    rw [wa, da]
    refine hd.codes_step hs.ground hs.sound hw hp t.tick hz ?_ ?_ ?_ ?_
      r hr.1 (congrArg Chord.slots hc) (fun y _ => congrFun hg y) x hx'
    · intro u hu; simp only [World.scroll, he _ hu.ne]
    · intro u hu y _; simp only [World.scroll, he _ hu.ne]
    · intro u _ hu y _; simp only [World.scroll, he _ (low _ hu)]
    · intro a _ ha y _; rw [A_eq, A_eq, he _ (low _ ha)]
  have wave : j.base.law.linF j.base.g r.g (j.base.phi x) = f (j.base.phi x) :=
    hl.wave ⟨x, ⟨hx', trivial⟩, rfl⟩
  unfold Job.action Panel.rate
  rw [hg, dp]
  refine (hs.ground.macro_diagonal r hr.1 hr.2 x hx).trans ?_
  simp only [pullTen, tensor, wave]

/-- Restore a macro residual: actual edit and solution of mean
equations. The action calculation uses regular metric increments
on the arena; cancel on both charts (snag unchanged on the room). -/
lemma Tunic.restore (h : s.Tunic w z) (ht : t.tick = z) (hk : t.k = 0)
    {late : Bool} (hl : (s.pin && z.δ) = late)
    {f : ℋ TenF} (hm : Ev (Message s.v w t f))
    {r : ℋ (Aug.Run c ℝ)} {μ : ℋ Source.Profile}
    (hr : Restoration j s.K late f μ r)
    (hq : j.order ≠ 1 → Ev (μ = 0)) :
    ∃ d : ℋ (World j), Walk z w d ∧ s.Sounded d z ∧ Ev (Repair s.v w d t r) := by
  subst z; subst late
  -- Macro increment; pave and rephase.
  let g : ℋ (Chord c) := (j.base.linPull r, r.slots, μ)
  have hg : Chord.Suitable j s.K s.pin t.tick g := by
    obtain ⟨ha, hb⟩ := hr.chord h.ground
    refine ⟨ha, Ev.all fun ho => ?_, hb, fun h1 => (hq h1).mono fun e _ => e⟩
    exact False.elim (Nat.not_even_iff_odd.mpr ho ((Tick.exists_mean _).mp ⟨t, rfl, hk⟩))
  have ha := Chord.Suitable.disk.add (h.healthy.safe t.tick).chord hg
  obtain ⟨u, wu, hu, he, hc⟩ := h.pave ha fun _ =>
    hr.dug h.ground h.healthy h.new_tick h.dug
  obtain ⟨d, ud, hd, hs⟩ := h.rephase hu wu.touch he
  have wd := wu.trans (Walk.paint ud)
  have ed : Ev ((d t.tick).chord - (w t.tick).chord = (j.base.linPull r, r.slots, μ)) := by
    evt [ud, hc]; rw [← ud.same.chord, hc]; exact add_sub_cancel_left _ _
  have repair : Ev (Repair s.v w d t r) := by
    evt [ed, wd.touch, hs] with ed touch hs
    exact ⟨touch, fun x _ => congrFun (metric_edit ed) x, fun i n => hs i n t rfl⟩
  refine ⟨d, wd, hd.sounded ?_, repair⟩
  intro a ht ha
  obtain rfl : a = t := Tone.ext_tick ht (ha.trans hk.symm)
  -- Exact residual change.
  have hn := h.new_tick.ne'
  have reg := hr.smooth h.ground
  evt [ed, repair, h.weft, hd.weft, hm, h.reads, hd.reads, h.force.smooth, hr.lin, reg]
    with ed repair hw hd hm readsW readsD hp lin reg
  exact hw.restore hk hn hd hm.bass repair.touch.stored repair.sing
    (action_edit h.toScene hp hw.neat hd.neat hn readsW readsD
      repair.touch lin reg ed)

/-! ## Phase solve

The initial phase solve at a tick need not be final. It can
be used on a regular prepared state to read an incoming
discrepancy, or to finally match once the controller (or
quiet toggle) has been applied. We track it as editing
just the exterior phase. -/

/-- Phase-only edit. -/
structure Pitch (z : Tick) (w d : World j) : Prop extends Hold z w d where
  fork : (w z).fork = (d z).fork
  notes : (w z).notes = (d z).notes

namespace Pitch
section
omit [c.Ready]

section
variable {w d u : World j}

lemma trans (a : Pitch z w d) (b : Pitch z d u) : Pitch z w u :=
  ⟨⟨a.touch.trans b.touch, a.chord.trans b.chord, a.ink.trans b.ink⟩,
    a.fork.trans b.fork, a.notes.trans b.notes⟩

lemma snag (a : Pitch t.tick w d) (v : j.Venue) (i : j.Id) (n : ℤ) :
    w.snag v i n t = d.snag v i n t := by rw [snag_eq, snag_eq, a.fork]

lemma cpΦ (a : Pitch t.tick w d) (v : j.Venue) (B : Branch) :
    w.cpΦ v t B = d.cpΦ v t B := by
  funext i n
  unfold World.cpΦ
  rw [cp_pitch, cp_pitch, a.fork]

lemma repair (a : Pitch t.tick w d) {r} (b : Repair v u w t r) : Repair v u d t r := by
  refine ⟨b.touch.trans a.touch, ?_, fun i n => ?_⟩
  · have hg : w.extPanel.g t = d.extPanel.g t := congrArg Chord.metric a.chord
    rw [← hg]
    exact b.metric
  · rw [← a.snag]; exact b.sing _ _

end

lemma walk (a : Ev (Pitch z w d)) : Walk z w d :=
  ⟨a.mono (·.touch), a.mono (·.notes)⟩

lemma prepared (a : Ev (Pitch z w d)) (h : s.Prepared w z)
    (b : s.Tunic d z) : s.Prepared d z := by
  refine ⟨b, fun i n t ht hk l => ?_⟩
  obtain ⟨u, hu, he⟩ := h.regular i n t ht hk l
  refine ⟨u, hu, ?_⟩
  evt [he, a]
  rw [← a.coil a.fork]
  exact he

end

lemma sounded (a : Ev (Pitch z w d)) (h : s.Sounded w z)
    (b : s.Tunic d z) : s.Sounded d z := by
  refine h.edit b (a.mono (·.toHold)) ?_
  evt [a]; rintro t rfl; exact a.snag s.v

end Pitch

lemma Tunic.write_phase (h : s.Tunic w z)
    (φ : ℋ ScalF) (hp : SuitablePhase s.v s.K s.pin z φ) :
    ∃ d : ℋ (World j), Ev (Pitch z w d) ∧ s.Tunic d z ∧ Ev ((d z).phase = φ) := by
  have hz := h.healthy.safe z
  obtain ⟨d, hd, ht, he⟩ := h.write
    ((w z).chord, (w z).ink, φ, (w z).notes, (w z).fork)
    ⟨hz.chord, hz.ink, hp, hz.notes, hz.echo⟩
  have a : Ev (Pitch z w d) := by
    evt [he, ht]
    refine ⟨⟨ht, ?_, ?_⟩, ?_, ?_⟩ <;> rw [he] <;> rfl
  exact ⟨d, a, h.edit hd.healthy (a.mono (·.toHold)) (a.mono (·.fork)),
    he.mono fun e => congrArg Leaf.phase e⟩

/-- Phase trial. At this point only the incoming cut in the pin
variation might have a nonzero discrepancy. -/
structure Trial (s : Track j) (w : ℋ (World j)) (t : Tone) : Prop where
  eik : Ev (Eik s.v w t)
  gap (B : Branch) (_ : (s.pin && t.δ) = false ∨ B = .outgoing) :
    Ev (Tag.Along (w.gap s.v t B) 0)

lemma Trial.light (h : s.Trial w t) (a : s.Sounded w z)
    (ht : t.tick = z) (hk : t.k = 0)
    (hi : Ev (Tag.Along (w.gap s.v t .incoming) 0)) : s.Lit w z := by
  subst z
  apply a.light
  · intro u hu he
    obtain rfl : u = t := Tone.ext_tick hu (he.trans hk.symm)
    exact h.eik
  · intro u hu he
    obtain rfl : u = t := Tone.ext_tick hu (he.trans hk.symm)
    rintro (_ | _)
    · exact hi
    · exact h.gap _ (.inr rfl)

/-- Do a phase trial. Works already on a tunic because it doesn't
need the mean equation or even regularity of the mean residual. -/
lemma Tunic.trial (h : s.Tunic w z) (ht : t.tick = z) (hk : t.k = 0) :
    ∃ d : ℋ (World j), Ev (Pitch z w d) ∧ s.Tunic d z ∧ s.Trial d t := by
  subst z
  -- First use zero as phase coefficient. Then the diagonal phase solve.
  obtain ⟨u, wu, hu, e₀⟩ := h.write_phase 0 SuitablePhase.disk.zero
  obtain ⟨φ, ha, he⟩ := hu.phase hu.routed hu.step_pos hk e₀ (hu.idle_f hu.healthy _)
    (p := u.cpΦ s.v t) (hu.cpΦ_good le_rfl)
  have hn := Nat.not_odd_iff_even.mpr ((Tick.exists_mean _).mp ⟨t, rfl, hk⟩)
  obtain ⟨d, ud, hd, ed⟩ := hu.write_phase φ
    ⟨ha, Ev.all (fun h => (hn h).elim), he.mono (·.1)⟩
  refine ⟨d, ?_, hd, ?_, ?_⟩
  · evt [wu, ud]; exact wu.trans ud
  · evt [he, ud, ed, e₀, hu.healthy.shape, hd.healthy.shape] with he ud ed e₀ hu hd
    refine hu.solve_phase hd h.toScene h.new_tick.ne' hk
      (fun a ha => .of_eq (ud.touch _ ha.ne)) ud.chord ?_
    rw [e₀, sub_zero, ed]
    exact he.2.1
  · intro B hB
    evt [he, ud, ed]
    rw [Chart.gap_iff, ← ud.cpΦ]
    have e : d.epΦ s.v t B = s.v.mark B φ := by
      funext i n
      unfold World.epΦ
      rw [ep_φ, ed]; rfl
    rw [e]
    exact he.2.2 B hB

lemma Sounded.trial (h : s.Sounded w z) (ht : t.tick = z) (hk : t.k = 0) :
    ∃ d : ℋ (World j), Ev (Pitch z w d) ∧ s.Sounded d z ∧ s.Trial d t := by
  obtain ⟨d, e, hd, hd'⟩ := h.toTunic.trial ht hk
  exact ⟨d, e, Pitch.sounded e h hd, hd'⟩

/-- Read a phase discrepancy as signal (pin, for use at mean).
`dispatch` gives extension from cut data, agreeing through working
width. Use after a trial. -/
lemma Shell.discrepancy (h : s.Shell w z) (ht : t.tick = z)
    (hl : (s.pin && z.δ) = true) :
    ∃ b : ℋ (Signal j), Fine s.K b ∧ Ev (Tag.Along (w.gap s.v t .incoming) b) := by
  subst z
  have hg : Tag.Good s.K true (w.gap s.v t .incoming) := by
    rw [← hl]; exact (h.epΦ_good t _).sub (h.cpΦ_good le_rfl _)
  obtain ⟨q, hq, he⟩ := h.dispatch hg
  exact ⟨q, hq, he.mono fun e i n => (e i n).symm⟩

/-! ### Incoming phase uniqueness

After a quiet toggle the incoming cut value in the exterior doesn't change.
-/

/-- No freedom at the incoming cut in retarded phase transport. -/
lemma incoming_unique (hs : Scene v) (n : ℤ)
    {f : ScalF}
    (hf : ∀ x ∈ v.band i (2*j.w), CAt 1 f x ∧ eOp j i f x = 0)
    (he : ∀ x ∈ v.exterior, j.echo n x 0 ≤ 0 → f x = 0)
    {y : Pt} (hy : y ∈ Labels (j.beam i).o (2*j.w)) :
    f (v.cutPt i .incoming y) = 0 := by
  let t := v.cutTime i .incoming
  let p := (j.beam i).a.fire j.G y
  have hy' := labels_mono hs.gain hy
  have ht : t ≤ (j.beam i).hi := hs.cut_hi i .incoming
  -- The whole backtrace remains on the exterior band.
  have band (r) (hr : r ≤ t) : p r ∈ v.band i (2*j.w) := hs.fire_in hs.two.2 hy hr
  -- Start far enough back.
  let s := min t (-(n * j.root.L))
  have hst : s ≤ t := min_le_left _ _
  have hys : y 0 ∉ uIcc s t := by
    rw [uIcc_of_le hst]
    have h : 0 < -1 * (t - y 0) := hs.cut_sign hy' .incoming
    exact fun h' => by linarith only [h, h'.2]
  refine hs.unique_phase hy' ht (band t le_rfl).1.1 (hst.trans ht) (band s hst).1.1 hys ?_
    (he _ (band s hst).1 ?_)
  · rw [uIcc_of_le hst]
    exact fun r hr => hf _ (band r hr.2)
  · rw [j.echo_time, Axis.fire_time]
    linarith only [show s ≤ -(n * j.root.L) from min_le_right _ _]

lemma incoming_same (hs : Scene v) {pin : Bool} {w d : World j}
    (hw : Shape v pin w) (hd : Shape v pin d)
    (hz : t.tick ≠ 0) (hk : t.k = 0)
    (hl : (pin && t.tick.δ) = true)
    (he : Eik v w t) (hf : Eik v d t)
    (lo : ∀ z < t.tick, Parallel w d z)
    (hc : (w t.tick).chord = (d t.tick).chord) :
    Tag.Along (w.epΦ v t .incoming) (d.epΦ v t .incoming) := by
  intro i n y hy
  apply sub_eq_zero.mp
  refine incoming_unique hs n (f := (w.ep n).φ t - (d.ep n).φ t) ?_ ?_ hy
  · intro x hx
    have a := hw.sight hs n hx t.tick
    have b := hd.sight hs n hx t.tick
    refine ⟨CAt.lower ((a.φ _ le_rfl).sub (b.φ _ le_rfl)) le_top, ?_⟩
    have h := a.optic b.toSmooth (ep_below hz lo n x) hk
    rw [(hw.eik_band hs).mp he _ _ _ hx, (hd.eik_band hs).mp hf _ _ _ hx, sub_self,
      ep_g, ep_g, hc, sub_self, Panel.Sight.drive_zero, sub_zero] at h
    exact Complex.ofReal_eq_zero.mp h.symm
  · intro x hx hy
    have a := hw.rhythm.phase t.tick
    have b := hd.rhythm.phase t.tick
    rw [Scroll.Repeat, ite_eq_left hl] at a b
    have hx' := (hs.echo_ext (n := n)).mpr hx
    exact sub_eq_zero.mpr ((a _ hx' hy).trans (b _ hx' hy).symm)

/-- With toggle input given by old gap, solve for phase again;
new gap is zero (incoming exterior phase unchanged by transport). -/
lemma toggle_gap (hs : Scene v) {pin : Bool} {w d u : World j}
    (hw : Shape v pin w) (hu : Shape v pin u)
    (hz : t.tick ≠ 0) (hk : t.k = 0)
    (hl : (pin && t.tick.δ) = true)
    (he : Eik v w t) (hf : Eik v u t)
    {y : Signal j} (hy : Tag.Along (w.gap v t .incoming) y)
    (ht : Toggled v w d t y) (hp : Pitch t.tick d u) :
    Tag.Along (u.gap v t .incoming) 0 := by
  have lo (z) (hz : z < t.tick) : Parallel w u z := by
    have g := ht.parallel z
    constructor <;> rw [← hp.touch _ hz.ne]
    · exact g.chord
    · exact g.ink
    · exact g.phase
    · exact g.notes
  have hi := incoming_same hs hw hu hz hk hl he hf lo ((ht.parallel _).chord.trans hp.chord)
  rw [Chart.gap_iff, ← hp.cpΦ]
  intro i n x hx
  rw [← hi i n hx]
  exact sub_left_inj.mp ((hy i n hx).trans (ht.incoming i n hx).symm)

/-! ## Recurrence -/

lemma Tunic.odd (h : s.Tunic w z) (hn : ¬Even z.n) : s.Lit w z := by
  rw [← z.exists_mean] at hn
  exact (h.sounded fun t ht hk => (hn ⟨t, ht, hk⟩).elim).light
    (fun t ht hk => (hn ⟨t, ht, hk⟩).elim)
    (fun t ht hk => (hn ⟨t, ht, hk⟩).elim)

omit [c.Ready] in
lemma Walk.opening (h : Walk z w d) (ho : s.Opening w) (hz : ¬z ≤ s.e) : s.Opening d :=
  ho.congr fun t ht => h.touch.mono fun e => e t (by rintro rfl; exact hz ht)

lemma Lit.finish (h : s.Lit w z) (hc : s.CanEnd w z)
    (he : Ev ((w z).notes = 0)) :
    ∃ d : ℋ (World j), Ev (Touch z w d) ∧ s.Healthy d ∧ ∀ t ≤ z, s.Runs d t := by
  obtain ⟨d, e, hd, hr⟩ := h.complete hc he
  have hu := h.toSession.edit hd e
  exact ⟨d, e, hd, fun t ht => ht.eq_or_lt.elim (by rintro rfl; exact hr) (hu.lower _)⟩

omit [c.Ready] in
lemma Fits.variation (hf : s.Fits) {n : ℕ} (hn : 0 < n) (hw : s.Healthy w)
    (hl : ∀ t < ⟨n, true⟩, s.Runs w t) : s.Session w ⟨n, true⟩ :=
  ⟨⟨hf, hw⟩, hn, hl, by intro _ h; cases h⟩

variable {n : ℕ}

/-- Also accounting for a resonant window edit. -/
structure Bend (n : ℕ) (w d : ℋ (World j)) : Prop where
  frame : Ev (Window n w d)
  notes : Ev ((w ⟨n, true⟩).notes = (d ⟨n, true⟩).notes)

section
omit [c.Ready]
lemma touch_frame (h : Ev (Touch ⟨n, true⟩ w d)) : Ev (Window n w d) :=
  h.mono fun e t ht => e t (by
    rintro rfl; exact ht ⟨⟨Nat.sub_le .., le_rfl⟩, le_rfl⟩)

lemma frame_trans {u : ℋ (World j)} (h : Ev (Window n w d)) (g : Ev (Window n d u)) :
    Ev (Window n w u) := by
  evt [h, g]
  exact fun t ht => (h t ht).trans (g t ht)

lemma Walk.bend (h : Walk ⟨n, true⟩ w d) : Bend n w d := ⟨touch_frame h.touch, h.notes⟩

lemma Bend.trans {u : ℋ (World j)} (h : Bend n w d) (g : Bend n d u) :
    Bend n w u := by
  refine ⟨frame_trans h.frame g.frame, ?_⟩
  evt [h.notes, g.notes] with a b; exact a.trans b

lemma blank (h : Ev ((w z).notes = (d z).notes)) (he : Ev (w z = 0)) :
    Ev ((d z).notes = 0) := by
  evt [h, he]; rw [← h, he]; rfl
end

namespace Funded
variable (hf : s.Funded)
include hf

omit [c.Ready] in
lemma can : s.CanEnd w z := fun _ _ => .inl hf.width_zero

/-! ### Primal step -/

lemma macro_primal {f : ℋ TenF} (h : MacroForce j s.K false f) :
    ∃ (μ : ℋ Source.Profile) (r : ℋ (Aug.Run c ℝ)),
      Restoration j s.K false f μ r ∧ (j.order ≠ 1 → Ev (μ = 0)) := by
  by_cases h1 : j.order = 1
  · obtain ⟨μ, r, hr⟩ := h.restore hf.ground (hf.train h1).1
    exact ⟨μ, r, hr, fun g => False.elim (g h1)⟩
  obtain ⟨r, hr⟩ := h.restore_stable hf.ground (hf.carve h1).2
  exact ⟨_, r, hr, fun _ => Ev.all rfl⟩

/-- In the primal step, use periodic restoration before solving for phase. -/
lemma primal_lit (h : s.Session w z) (hp : z.δ = false) :
    ∃ d : ℋ (World j), Walk z w d ∧ s.Lit d z := by
  obtain ⟨p, wp, a⟩ := h.prepare
  by_cases hn : Even z.n
  case neg => exact ⟨p, wp, a.odd hn⟩
  obtain ⟨t, rfl, hk⟩ := z.exists_mean.mpr hn
  have hl : (s.pin && t.tick.δ) = false := by rw [hp, Bool.and_false]
  obtain ⟨f, hg, hm⟩ := a.message rfl hk hl
  obtain ⟨μ, r, hr, hq⟩ := hf.macro_primal hg
  obtain ⟨u, pu, hu, -⟩ := a.restore rfl hk hl hm hr hq
  obtain ⟨d, ud, hd, trial⟩ := hu.trial rfl hk
  exact ⟨d, wp.trans (pu.trans (Pitch.walk ud)),
    trial.light hd rfl hk (trial.gap _ (.inl hl))⟩

omit [c.Ready] in
lemma primal_start (hn : j.order < n)
    (hw : s.Healthy w) (hl : ∀ t < ⟨n, false⟩, s.Runs w t)
    (he : Ev (w.Ends ⟨n-1, false⟩)) :
    s.Session w ⟨n, false⟩ ∧ Ev (w ⟨n, false⟩ = 0) ∧ ¬⟨n, false⟩ ≤ s.e := by
  have hp : 0 < n := (Nat.zero_le _).trans_lt hn
  refine ⟨⟨⟨hf.toFits, hw⟩, hp, hl, fun _ _ => he.mono (·.primal)⟩,
    he.mono fun e => e _ (fun g => Nat.not_le.mpr (show n-1 < n by omega) g.1), ?_⟩
  rw [hf.inject]; exact fun g => hn.not_ge g.1

/-- Include the special second primal order in Train. -/
lemma primal_finish (h : s.Lit w ⟨n, false⟩) (ho : s.Opening w)
    (he : Ev ((w ⟨n, false⟩).notes = 0)) :
    ∃ d : ℋ (World j), Ev (Touch ⟨n, false⟩ w d) ∧ s.Healthy d ∧ s.Runs d ⟨n, false⟩ ∧
      (j.order = 1 → n = 2 → s.Halt d) := by
  by_cases hn : j.order = 1 ∧ n = 2
  · obtain ⟨h1, rfl⟩ := hn
    obtain ⟨d, e, hd, hr, hh⟩ := hf.second h1 h ho he
    exact ⟨d, e, hd, hr, fun _ _ => hh⟩
  obtain ⟨d, e, hd, hr⟩ := h.complete hf.can he
  exact ⟨d, e, hd, hr, fun a b => (hn ⟨a, b⟩).elim⟩

/-! ### Variation step -/

omit [c.Ready] in
lemma pin_new : ¬⟨n, true⟩ ≤ s.e := by
  rw [hf.inject]
  exact fun g => (by decide : ¬true ≤ false) g.2

omit [c.Ready] in
lemma pin_late : (s.pin && (⟨n, true⟩ : Tick).δ) = true := Bool.and_eq_true_iff.mpr ⟨hf.active, rfl⟩

/-- The Train feedback step.

* The provisional solve at this order gives a macro message and an
  incoming cut discrepancy. It is a regular run through the nodes,
  not requiring all matching at this order.
* Ask the controller for device inputs `y`.
* Only now `shift`: this can change even the amplitude one order back.
  Still prepared at the current order. Compute the new macro message.
* The bridge theorem between these states produces **actual** emissions
  with the device-law moments from `y`, and the change
  in message has the corresponding source formula. This unlocks
  the controller guarantee: it restores the second message, tuning the
  phase readings as well.
* Apply the restoration, solving the phase again. The bridge theorem
  tells us our new incoming discrepancy is zero.
-/
lemma feedback (h1 : j.order = 1) (hn : 4 ≤ n) (he : Even n)
    (ht : t.tick = ⟨n, true⟩) (hk : t.k = 0)
    (h : s.Prepared w ⟨n, true⟩) (trial : s.Trial w t)
    (ho : s.Opening w) (hh : s.Halt w) :
    ∃ d : ℋ (World j), Bend n w d ∧ s.Lit d ⟨n, true⟩ := by
  obtain ⟨f, hg, hm⟩ := h.message ht hk hf.pin_late
  obtain ⟨b, hb, hb₀⟩ := h.discrepancy ht hf.pin_late
  obtain ⟨y, hy, control⟩ := (hf.train h1).2.select f hg b hb

  obtain ⟨p, A, hp, hs⟩ := hf.shift hn he hy h1 h ho hh
  have wp : Bend n w p := ⟨hs.shifted.mono (·.window), hs.shifted.mono (·.same.notes)⟩
  obtain ⟨f', hg', hm'⟩ := hp.message ht hk hf.pin_late

  obtain ⟨Z, hollow, emits, bridge⟩ := hf.pin_bridge h1 he hn ht hk
    h.toShell ho hp.toShell hy hs hm hm' trial.eik hb₀
  obtain ⟨r, hr, tuned⟩ := control f' hg' Z hollow emits

  obtain ⟨u, pu, hu, repair⟩ := hp.restore ht hk hf.pin_late hm' hr (fun _ => Ev.all rfl)
  obtain ⟨d, ud, hd, finalTrial⟩ := hu.trial ht hk
  refine ⟨d, wp.trans (pu.trans (Pitch.walk ud)).bend, finalTrial.light hd ht hk ?_⟩
  refine bridge r tuned d hd.toShell ?_ finalTrial.eik
  evt [repair, ud]; exact Pitch.repair (ht.symm ▸ ud) repair

/-- The quiet-start feedback step. Here we needn't front-load
the phase discrepancy trial: after restoration, the toggle
response supplies a sounded state again with no need for extra
restoration. -/
lemma quiet_feedback (h1 : j.order ≠ 1) (hn : 4 ≤ n)
    (ht : t.tick = ⟨n, true⟩) (hk : t.k = 0)
    (h : s.Sounded w ⟨n, true⟩) (trial : s.Trial w t) (ho : s.Opening w) :
    ∃ d : ℋ (World j), Bend n w d ∧ s.Lit d ⟨n, true⟩ := by
  obtain ⟨y, hy, hb⟩ := h.discrepancy ht hf.pin_late

  obtain ⟨u, hu, wu⟩ := hf.toggle hn hy h1 h ho ht hk
  have wu' : Bend n w u := by
    have e : t.n = n := congrArg Tick.n ht
    exact ⟨wu.mono (fun a => e ▸ a.window), wu.mono fun a => (a.parallel _).notes⟩
  obtain ⟨d, ud, hd, finalTrial⟩ := hu.trial ht hk

  refine ⟨d, wu'.trans (Pitch.walk ud).bend, finalTrial.light hd ht hk ?_⟩
  evt [h.healthy.shape, hd.healthy.shape, trial.eik, finalTrial.eik, hb, wu, ud]
    with hw hd eikW eikD hb wu ud
  exact toggle_gap hf.toScene hw hd
    (ht.symm ▸ h.new_tick.ne') hk (by rw [ht]; exact hf.pin_late)
    eikW eikD hb wu (ht.symm ▸ ud)

/-- Either type of feedback step, or odd power. -/
lemma pin_lit (hn : 4 ≤ n) (h : s.Session w ⟨n, true⟩) (ho : s.Opening w)
    (hh : j.order = 1 → s.Halt w) :
    ∃ d : ℋ (World j), Bend n w d ∧ s.Lit d ⟨n, true⟩ := by
  obtain ⟨p, wp, hp⟩ := h.prepare
  by_cases he : Even n
  case neg => exact ⟨p, wp.bend, hp.odd he⟩
  obtain ⟨t, ht, hk⟩ := (⟨n, true⟩ : Tick).exists_mean.mpr he
  by_cases h1 : j.order = 1
  · -- Training
    obtain ⟨u, pu, hu, trial⟩ := hp.trial ht hk
    have wu := wp.trans (Pitch.walk pu)
    have hh' : s.Halt u :=
      (hh h1).congr (wu.touch.mono fun e => e _ (fun g => by cases g))
    obtain ⟨d, ud, hd⟩ := hf.feedback h1 hn he ht hk (Pitch.prepared pu hp hu)
      trial (wu.opening ho hf.pin_new) hh'
    exact ⟨d, wu.bend.trans ud, hd⟩
  · -- Carving
    obtain ⟨f, hg, hm⟩ := hp.message ht hk hf.pin_late
    obtain ⟨r, hr⟩ := hg.restore_pin_stable hf.ground (hf.carve h1).2
    obtain ⟨a, pa, ha, -⟩ := hp.restore ht hk hf.pin_late hm hr (fun _ => Ev.all rfl)
    obtain ⟨u, au, hu, trial⟩ := ha.trial ht hk
    have wu := wp.trans (pa.trans (Pitch.walk au))
    obtain ⟨d, ud, hd⟩ := hf.quiet_feedback h1 hn ht hk hu trial (wu.opening ho hf.pin_new)
    exact ⟨d, wu.bend.trans ud, hd⟩

end Funded

end

-- end internal

/-! ## API -/

public section
noncomputable section

variable {c : Source.Config} [c.Ready] {j : Job c}

open Set

variable {s : Track j} {w : ℋ (World j)}

/-- Advance primal one tick after the injection order.

Edit no other ticks. Only need to return solve at the new tick:
earlier solves persist by locality. In Train return also the halt
(no outer node amplitude at second order) if this is the
second-order step.

`_hr` records the intended zero-target regime (not needed). -/
theorem Funded.advance (hf : s.Funded) (_hr : Ev (s.r = Target.zero))
    {n : ℕ} (hn : j.order < n)
    (hw : s.Healthy w) (ho : s.Opening w)
    (hl : ∀ t < ⟨n, false⟩, s.Runs w t)
    (he : Ev (w.Ends ⟨n-1, false⟩)) :
    ∃ d : ℋ (World j), s.Healthy d ∧ s.Runs d ⟨n, false⟩ ∧
      (j.order = 1 → n = 2 → s.Halt d) ∧
      Ev (∀ t ≠ ⟨n, false⟩, w t = d t) := /-impl-/ by
  obtain ⟨h, he', hz⟩ := hf.primal_start hn hw hl he
  obtain ⟨u, wu, hu⟩ := hf.primal_lit h rfl
  obtain ⟨d, ud, hd, hr, hh⟩ := hf.primal_finish hu (wu.opening ho hz) (blank wu.notes he')
  exact ⟨d, hd, hr, hh, touch_trans wu.touch ud⟩

/-- Advance the variation in a pin problem. This is the case where we
can also make changes at *earlier* variation ticks. -/
theorem Funded.pinStep (hf : s.Funded)
    {n : ℕ} (hn : 4 ≤ n)
    (hw : s.Healthy w) (ho : s.Opening w)
    (hh : j.order = 1 → s.Halt w)
    (hl : ∀ t < ⟨n, true⟩, s.Runs w t)
    (he : Ev (w ⟨n, true⟩ = 0)) :
    ∃ d : ℋ (World j), s.Healthy d ∧
      (∀ t ≤ ⟨n, true⟩, s.Runs d t) ∧
      Ev (∀ t ∉ Icc (⟨n-4, true⟩ : Tick) ⟨n, true⟩, w t = d t) := /-impl-/ by
  obtain ⟨u, wu, hu⟩ := hf.pin_lit hn (hf.variation (by omega) hw hl) ho hh
  obtain ⟨d, ud, hd, hr⟩ := hu.finish hf.can (blank wu.notes he)
  exact ⟨d, hd, hr, frame_trans wu.frame (touch_frame ud)⟩

/-- Variation step for odd testing orders. Reuses preparation
and fast finishing. No other ticks changed. `_hp` records the
intended no-pin regime (not needed). -/
theorem Fits.odd_order (hf : s.Fits) (_hp : s.pin = false)
    {n : ℕ} (hn : Odd n)
    (hw : s.Healthy w)
    (hl : ∀ t < ⟨n, true⟩, s.Runs w t)
    (hc : ∀ (i : j.Id) (k : ℋ ℤ), Corner.Coil.CanFinish (s.v.hub i s.b) (w.coil i k) ⟨n, true⟩)
    (he : Ev (w ⟨n, true⟩ = 0)) :
    ∃ d : ℋ (World j), s.Healthy d ∧
      (∀ t ≤ ⟨n, true⟩, s.Runs d t) ∧
      Ev (∀ t ≠ ⟨n, true⟩, w t = d t) := /-impl-/ by
  obtain ⟨u, wu, hu⟩ := (hf.variation hn.pos hw hl).prepare
  obtain ⟨d, ud, hd, hr⟩ := (hu.odd (Nat.not_even_iff_odd.mpr hn)).finish
    (CanEnd.edit hc wu.touch) (blank wu.notes he)
  exact ⟨d, hd, hr, touch_trans wu.touch ud⟩

/-- Matching of a leading injection. -/
lemma Fits.open_sync (hf : s.Fits)
    (hw : s.Healthy w) (ho : s.Opening w)
    (hc : ∀ (i : j.Id) (k : ℋ ℤ), Corner.Coil.Works (s.v.hub i s.b) s.K (w.coil i k) s.e)
    {t : Tone} (ht : t.tick ≤ s.e) :
    Ev (World.Sync s.v w t) := /-impl-/ by
  have h : s.Shell w s.e := ⟨⟨hf, hw⟩, fun i n => works_open (hc i n)⟩
  evt [h.song ho ht, h.chart] with g k
  exact ⟨k.join_amp_sync ht g.1, k.join_phase_sync ht (fun _ => g.2)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Track
