module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailFloorScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Cfg.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Ret
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Voice

/-!
# Running the trim: inputs ([V] K, trench)

We need the strong alignment trim at **full mask** (both plot parameters
to all orders) as well as through tick rectangles. We work in a tiny
parameter neighborhood (gauge-infinitesimal, `Shallow`). Given regular
metric and slot bounds on the plot (`Concert`), we want to run the trim
there. We prepare all the inputs here.

* `Concert` is based only via the pitch at the plot origin.
  `Score.concert`: this works for the regular lane despite its spacetime
  extension. It is enough: pitch stays nearby and is safe. We get
  trace bounds and voice stability by perturbation from the station.
  This all works on any open past, because time dependence beyond
  pitch in the trace/error formulas folds (periodic frozen data).
* `Strike.armed`: supply also small residual through the mask, and
  get the general trim hypotheses (`Third.Wedge.TrimInput`).
* `Concert.full`: automatically at full mask, by allowing **tension**.
  Inflate parameter prices to make the residual small to all orders
  (charged to the plot offset and inverse price). There's no net loss
  in bounds because this works with arbitrarily soft tension: `release`.
  We provide tools for this in the first section.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Accelerate

local notation "𝔓" => ℝ × ℝ

variable {G : Gauge}

/-! ### Working on a tiny neighborhood -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Tiny in gauge `G`: even with allowed losses, tending to zero. -/
def Shallow (G : Gauge) (x : ℋ E) : Prop := ¬G.Dom (1 : ℋ ℝ) ‖x‖

namespace Shallow
variable {x : ℋ E}

theorem zero : Shallow G (0 : ℋ E) := by
  intro h
  simpa using (h.ne_of_ne (Ev.all one_ne_zero))

theorem cv (h : Shallow G x) : Cv x 0 :=
  cv_zero_iff.mpr (fun e => h e.of_ordinary)

theorem unit (h : Shallow G x) : Ev (‖x‖ ≤ 1) :=
  Cv.ev h.cv (p := (‖·‖ ≤ 1)) <|
    continuous_norm.continuousAt (ge_mem_nhds (by simp))

theorem dom (h : Shallow G x) : G.Dom x 1 :=
  h.cv.dom.of_ordinary

theorem trans (h : Shallow G x) {y : ℋ F}
    (hy : G.Dom y ‖x‖) : Shallow G y :=
  fun e => h (e.trans hy.norm)

theorem of_dom {a : ℋ ℝ} (ha : Shallow G a)
    (hx : G.Dom x a) : Shallow G x :=
  ha.trans hx.abs_right

theorem inv {a : ℋ ℝ} (h : ¬G.Dom a 1) : Shallow G a⁻¹ := by
  intro he
  apply h
  have e' : G.Dom (1 : ℋ ℝ) a⁻¹ := he.mono (Ev.all (by intro; simp))
  simpa using e'.inv_real (Ev.all one_ne_zero)
end Shallow
end

/-- Tension (musical metaphor): a gauge-huge price for differentiating in plot parameters.
We can ignore this loss at the end by testing at every such price. -/
structure Tension (G : Gauge) (r : ℋ ℝ) : Prop where
  big : ¬G.Dom r 1
  one : Ev (1 ≤ r)

theorem tension (G : Gauge) : ∃ r : ℋ ℝ, Tension G r :=
  let ⟨r, hr, hp⟩ := Gauge.Dom.exists_big G
  ⟨r, hr, hp⟩

/-- Small error level: size of the parameter plus the inverse price. -/
def slack (e : 𝔓) (r : ℝ) := ‖e‖ + r⁻¹

def toll {ι : Type} (r : ℝ) : (Unit ⊕ Unit) ⊕ ι → ℝ := Sum.elim (fun _ => r) 1

variable {e : ℋ (𝔓)} {r : ℋ ℝ}

theorem Shallow.slack_level (he : Shallow G e) (hr : Tension G r) :
    Shallow G (slack e r) := by
  rcases Gauge.Dom.total (G := G) ‖e‖ r⁻¹ with h|h
  · exact (inv hr.big).of_dom (h.add .refl)
  · exact he.trans (Gauge.Dom.refl.add h)

theorem Tension.below (hr : Tension G r) : Ev (‖e‖ < slack e r) :=
  hr.one.mono fun h => lt_add_of_pos_right _ (inv_pos.mpr (one_pos.trans_le h))

theorem toll_ge (hr : Ev (1 ≤ r)) {ι : Type} (i : (Unit ⊕ Unit) ⊕ ι) :
    G.Dom (1 : ℋ ℝ) (toll r i) := by
  cases i
  · exact .of_le (hr.mono fun h => (norm_one.trans_le h).trans (le_abs_self _))
  · exact .refl

section
open scoped EvRW
variable {X F ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : ℋ X} {f : ℋ (𝔓 × X → F)}

/-- Release the tension by underspill at each word. -/
theorem release (h : ∀ r : ℋ ℝ, Tension G r → G.Sym ⊤ f (e, x) (toll r) 1) :
    G.Sym ⊤ f (e, x) 1 1 := by
  constructor
  · obtain ⟨_, hr⟩ := tension G
    exact (h _ hr).uc
  intro w _ _
  obtain ⟨r, hr, hb⟩ := Gauge.Dom.underspill (G := G)
    (p := fun r => ‖pds w f (e, x)‖ ≤ |r| * |1 * (w.map (toll r)).prod|)
    (fun r hr hp => ((h _ ⟨hr, hp⟩).bound w le_top).factor_big hr)
  refine (hr.abs_left.apply (hb.mono And.right)).trans ?_
  simp only [one_mul]
  refine Gauge.Dom.list_prod w ?_
  rintro (_|_) _
  · exact hr
  · exact .refl

theorem Shallow.transfer (he : Shallow G e) {g : ℋ (𝔓 × X → F)}
    (hf : G.Sym ⊤ f (e, x) 1 1)
    (hd : ∀ r : ℋ ℝ, Tension G r →
      G.Sym ⊤ (fun z => g z - f z) (e, x) (toll r) (slack e r)) :
    G.Sym ⊤ g (e, x) 1 1 := by
  have h := release fun _ hr => (hd _ hr).mono (he.slack_level hr).dom
  simpa only [sub_add_cancel] using h.add hf

omit [Axes X ι] in
private theorem segment_point (he : Shallow G e)
    (y : ℋ (𝔓 × X)) (hy : Ev (y ∈ segment ℝ ((0 : 𝔓), x) (e, x))) :
    Shallow G y.1 ∧ Ev (y.2 = x) := by
  have hy' : Ev (‖y.1‖ ≤ |‖e‖| ∧ y.2 = x) := by
    evt [hy]
    have hc := (convex_closedBall (0 : 𝔓) ‖e‖).prod (convex_singleton x)
    simpa using hc.segment_subset (by simp) (by simp) hy
  exact ⟨he.trans (.of_le (hy'.mono And.left)), hy'.mono And.right⟩

/-- The difference from the central plot drops to the slack level if
paying for parameter derivatives. Use a segment estimate, with the
first projection itself of that size. -/
theorem Shallow.difference [Fintype ι] (he : Shallow G e) (hr : Tension G r)
    (hf : ∀ z : ℋ (𝔓), Shallow G z → G.Sym ⊤ f (z, x) 1 1) :
    G.Sym ⊤ (fun z => f z - f (0, z.2)) (e, x) (toll r) (slack e r) := by
  have hid : G.Drift ⊤ (fun z => z) (e, x) (toll r) 1 :=
    Gauge.Drift.id.cost (toll_ge hr.one)
  have hd : G.Sym ⊤ (fun z => z.1) (e, x) (toll r) (slack e r) := by
    refine Gauge.Drift.sym ?_ (.of_le (hr.below.mono fun h => h.le.trans (le_abs_self _)))
    apply Gauge.Drift.of_linear (ContinuousLinearMap.fst ℝ (𝔓) X)
    rintro (i|i)
    · refine (Gauge.Dom.const _).mono ?_
      evt [hr.one] with h
      have hp := one_pos.trans_le h
      refine (abs_one.trans_le ?_).trans (le_abs_self _)
      exact (inv_mul_cancel₀ hp.ne').ge.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) hp.le)
    · exact .zero
  refine Gauge.Sym.comp_sub_one ?_ hid ((Gauge.Drift.const 0).prodMk hid.snd) ?_
  · refine (hd.prodMk (Gauge.Sym.zero (F := X))).congr ?_
    exact Ev.all <| Eventually.of_forall fun _ => Prod.ext (sub_zero _) (sub_self _)
  intro y hy
  obtain ⟨hs, hx⟩ := segment_point (x := x) he y hy
  have hf := (hf _ hs).drift.lower (l := ⊤+1) le_top
  evrw [← hx] at hf
  exact hf

/-- In particular, the change in value is tiny. The reference `b` may
depend on the test point. -/
theorem Shallow.delta [Fintype ι] (he : Shallow G e)
    (hf : ∀ z : ℋ (𝔓), Shallow G z → G.Sym ⊤ f (z, x) 1 1)
    {b : ℋ F} (hb : Ev (f (0, x) = b)) :
    Shallow G (f (e, x) - b) := by
  evrw [← hb]
  obtain ⟨_, hr⟩ := tension G
  exact (he.slack_level hr).of_dom (he.difference hr hf).val
end

/-- Room inside the tiny setting. -/
private theorem Shallow.room (he : Shallow G e) :
    ∃ U : ℋ (Set (𝔓)), Ev (U ∈ 𝓝 e) ∧ ∀ z : ℋ (𝔓), Ev (z ∈ U) → Shallow G z := by
  obtain ⟨r, hr⟩ := tension G
  refine ⟨{z | ‖z‖ ≤ slack e r}, hr.below.mono fun h =>
    continuous_norm.continuousAt.eventually (eventually_le_nhds h), fun z hz => ?_⟩
  exact (he.slack_level hr).of_dom (.of_le (hz.mono fun h => LE.le.trans h (le_abs_self _)))

/-- Localize to an internal neighborhood throughout a time interval. -/
theorem Shallow.localize (he : Shallow G e)
    {I : ℋ (Set ℝ)} {p : ℋ (𝔓 → ℝ → Prop)}
    (hp : ∀ z : ℋ (𝔓), Shallow G z → ∀ t : ℋ ℝ, Ev (t ∈ I) → Ev (p z t)) :
    Ev (∀ᶠ z in 𝓝 e, ∀ t ∈ I, p z t) := by
  obtain ⟨U, hU, hu⟩ := he.room
  have hb : Ev (∀ z ∈ U, ∀ t ∈ I, p z t) :=
    Ev.forall_imp.mpr fun z hz => Ev.forall_imp.mpr (hp z (hu z hz))
  evt [hU, hb]
  exact (eventually_mem_set.mpr hU).mono hb

/-! ### Configuration observations -/

open Tail Veil ER Wedge Cyl
variable {c : Source.Config} {j : Job c}
local notation "fwd" => j.root.v
local notation "ice" => j.base.par.base

namespace Chord

/-- The input to velocity along the ray. -/
def trace (q : Chord c) (j : Job c) (t : ℝ) : Cfg.Trace c :=
  (q.slots t, tape _ q.lab (q.event t), tape _ j.base.par.base.data (q.event t))

/-- Wedge trim configuration: stores the frame slots and the lab on
aligned coordinates. It reconstructs the lab via its own chart round
trip, valid near the ray (`Audible.cfg_germ`). -/
def cfg (q : Chord c) : Cfg c :=
  (fun t => (q.slots t).1, q.lab ∘ q.phi)

def voices (q : Chord c) (t) := (q.slots t).2

end Chord

def Pitch.trace (p : Pitch c) (j : Job c) (t : ℝ) : Cfg.Trace c :=
  (p.slots, p.lab, p.data j t)

theorem Pitch.Ready.reg_trace {p : Pitch c} (h : p.Ready) (hg : j.Acoustic) (t) :
    CAt ⊤ (fun z => z.1.trace j z.2) (p, t) :=
  ((reg_slots p).comp _ contDiffAt_fst).prodMk <|
    ((reg_lab h.1).comp _ contDiffAt_fst).prodMk (reg_data h.1 hg _)

namespace Chord.Audible
variable {q : Chord c} {t : ℝ} (h : q.Audible t)
include h

theorem trace_eq : q.trace j t = (q.pitch t).trace j t := by
  unfold Chord.trace Pitch.trace
  rw [h.pitch_lab h.valid]
  rfl

theorem cfg_germ : q.cfg.lab =ᶠ[𝓝 (q.event t)] q.lab :=
  h.undo.mono fun _ e => congrArg q.lab e.1

theorem cfg_trace : q.cfg.trace ice q.voices t = q.trace j t :=
  Prod.ext rfl (Prod.ext (tape_congr h.cfg_germ) rfl)

variable (hg : j.Acoustic)
include hg

theorem cfg_use : Source.Usable c.arity ice q.cfg.lab fwd t (q.slots t) :=
  (use_congr (h.lab_use hg) h.cfg_germ).1

theorem cfg_residual : q.cfg.residual fwd ice q.voices t = q.error j t :=
  congrArg (deriv q.slots t - ·) (use_congr (h.lab_use hg) h.cfg_germ).2

theorem cfg_system : q.cfg.system fwd ice t = Cfg.Trace.linear fwd (q.trace j t) := by
  rw [← h.cfg_trace]
  exact Cfg.Trace.voiceLin_linear (h.cfg_use hg)
end Chord.Audible

/-! ### Folding time -/

theorem pitch_data_shift {d} (h : Periodic (ice).data d) (p : Pitch c) (t) :
    p.data j (t+d) = p.data j t := by
  have e : p.slots.pose.event (t+d) = p.slots.pose.event t + X.cons d 0 := by
    rw [Source.Pose.event, Source.Pose.event, ← X.cons_add, add_zero]
  rw [Pitch.data, Pitch.data, e]
  exact tape_shift _ (Eventually.of_forall h)

theorem pitch_trace_shift {d} (h : Periodic (ice).data d) (p : Pitch c) (t) :
    p.trace j (t+d) = p.trace j t := by
  rw [Pitch.trace, Pitch.trace, pitch_data_shift h]

theorem pitch_error_shift {d} (h : Periodic (ice).data d) (p : Pitch c) (t) :
    p.error j (t+d) = p.error j t := by
  rw [Pitch.error, Pitch.error, pitch_data_shift h]

namespace Chord.Periodic
variable {q : Chord c}

theorem shift (h : q.Periodic j) {I} (ho : IsOpen I) :
    Chord.Shift q q j.root.L I :=
  ⟨ho, fun _ => h.slots _, fun _ => h.metric _⟩

theorem pitch (h : q.Periodic j) : Function.Periodic q.pitch j.root.L :=
  fun _ => (h.shift isOpen_univ).pitch trivial

end Chord.Periodic

variable [c.Ready] {t : ℋ ℝ}

namespace Ground
variable (h : Ground j)
include h

theorem data_periodic : Periodic (ice).data j.root.L :=
  Steer.Voice.periodic_base h.deck.good

theorem pitch_cont (t) : ContinuousAt j.chord.pitch t :=
  (((h.tuned t).metric.tape c.arity (l := 0) (by simp)).continuousAt.comp
    (f := fun t => X.cons t focus)
    (X.continuous_cons.comp (continuous_id.prodMk continuous_const)).continuousAt).prodMk
    ((h.tuned t).slots.tape (c.arity+1) (l := 0) (by simp)).continuousAt

/-- The station pitch has compact range. Thus any nearby pitch
is safe (the station staying in the open ready set). -/
theorem safe_of_cv_pitch {p : ℋ (Pitch c)} (hp : Cv (p - j.chord.pitch t) 0) :
    G.Safe {a | a.Ready} p := by
  have hc := h.station_periodic.pitch.compact_of_continuous h.acoustic.pos.ne'
    (continuous_iff_continuousAt.mpr h.pitch_cont)
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_cv_mem hc (Ev.all (mem_range_self t))
  have hp' : Cv p (j.chord.pitch u) := by simpa only [sub_add_cancel, zero_add] using hp.add hu
  exact hp'.safe (h.pitch_ready u).eventually

/-- Pair a safe pitch with a folded time for evaluating periodic operations. -/
theorem fold_pitch {p : ℋ (Pitch c)} (hp : G.Safe {a | a.Ready} p) (t : ℋ ℝ) :
    ∃ d : ℋ ℝ, Ev (Periodic (ice).data d) ∧ G.Safe {z | z.1.Ready} (p, t + d) := by
  obtain ⟨n, _, ht⟩ := slip_time_cv h.acoustic.pos t
  exact ⟨_, Ev.all (h.data_periodic.int_mul n),
    (hp.prod (ht.safe univ_mem)).mono fun _ h => h.1⟩

theorem safe_trace {q : ℋ (Chord c)} (ha : Ev (q.Audible t))
    (hp : G.Safe {a | a.Ready} (q.pitch t)) : G.Safe (Cfg.arena c) (q.trace j t) := by
  obtain ⟨_, hd, hs⟩ := h.fold_pitch hp t
  refine (hs.map (f := fun a => a.1.trace j a.2)
    (fun _ ha => (Pitch.Ready.reg_trace ha h.acoustic _).continuousAt.continuousWithinAt)
    (fun _ h => h)).congr ?_
  evt [hd, ha]
  rw [pitch_trace_shift hd, ha.trace_eq]

/-- Voice stability reference: stationary system as a function of trace
data. Apply exponential damping at the station itself. -/
theorem voice_stable (T : ℋ ℝ) :
    Ode.UStable G (fun t => Cfg.Trace.linear fwd (j.chord.trace j t)) T := by
  have eq : Source.voiceA ice j.base.g fwd j.root.frame =
      fun t => Cfg.Trace.linear fwd (j.chord.trace j t) := by
    rw [← h.chord_lab]
    exact funext fun t => Cfg.Trace.voiceLin_linear ((h.audible t).lab_use h.acoustic)
  rw [← eq]
  obtain ⟨ct, δ, hδ, C, d⟩ := Steer.Voice.voiceStable h.deck.good
  refine ⟨Ev.all fun _ _ => (contDiff_zero.mpr ct).contDiffAt, δ, hδ, fun t _ s hs => ?_⟩
  exact Gauge.Dom.of_const (C := C) (hs.mono fun hs => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact d _ _ hs)
end Ground

/-! ### Two-parameter regular plots -/

section
variable {X F ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem driftOne (G : Gauge) (x : ℋ X) : G.Drift ⊤ (fun z => z) x 1 1 :=
  .id

theorem tape_sym [Fintype ι] {x : ℋ X} {f : ℋ (𝔓 × X → F)}
    (hf : G.Sym ⊤ f (e, x) 1 1) (n) :
    G.Sym ⊤ (fun z => tape n (fun y => f (z.1, y)) z.2) (e, x) 1 1 := by
  refine Gauge.Sym.pi ?_
  rintro ⟨w, _⟩
  have h := hf.pds (w.map Sum.inr) (l := ⊤) le_top
  simp only [Pi.one_def, List.prod_map_one, mul_one] at h
  refine h.congr ?_
  evt [hf.uc w.length le_top] with hu
  exact hu.ev_nat.mono fun _ hu => pds_right w hu
end

/-- Regular plot based at the station pitch. -/
structure Concert (j : Job c) (G : Gauge) (I : Set ℝ) (p : ℋ (𝔓 → Chord c)) : Prop where
  past : Past I
  ground : Ground j
  origin : Ev ((p 0).pitch = j.chord.pitch)
  slots {e : ℋ (𝔓)} {t : ℋ ℝ} : Shallow G e → Ev (t ∈ I) →
    G.Sym ⊤ (fun z => (p z.1).slots z.2) (e, t) 1 1
  metric {e : ℋ (𝔓)} {x : ℋ Pt} : Shallow G e → Ev (x 0 ∈ I) →
    G.Sym ⊤ (fun z => (p z.1).metric z.2) (e, x) 1 1

variable {I : Set ℝ} {b : ℋ (Logbook c)}

theorem Score.concert (h : Score j G I b) : Concert j G I (b.low j) where
  past := Ev.const_iff.mp h.past
  ground := h.ground
  origin := h.card.mono fun h => funext h.base_pitch
  slots he ht := h.slots he.unit _ ht
  metric he hx := h.reg he.unit _ hx

namespace Concert
variable {p : ℋ (𝔓 → Chord c)}
    (h : Concert j G I p) (he : Shallow G e) (ht : Ev (t ∈ I))
include h he ht

omit [c.Ready] in
theorem axis : G.Sym ⊤ (fun z => (p z.1).metric z.2) (e, X.cons t focus) 1 1 :=
  h.metric he (by simpa using ht)

omit [c.Ready] in
theorem pitch : G.Sym ⊤ (fun z => (p z.1).pitch z.2) (e, t) 1 1 := by
  have hi := driftOne G (e, t)
  have hr := (hi.fst.prodMk ((hi.snd.prodMk (.const focus)).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap)).fits_one
  exact (hr.postSym (tape_sym (h.axis he ht) _)).prodMk (tape_sym (h.slots he ht) _)

theorem safe_pitch (G' : Gauge) : G'.Safe {a | a.Ready} ((p e).pitch t) :=
  h.ground.safe_of_cv_pitch (he.delta (f := fun z => (p z.1).pitch z.2)
    (fun _ he => h.pitch he ht) (h.origin.mono (congrFun · t))).cv

theorem audible : Ev ((p e).Audible t) := by
  evt [(h.axis he ht).uc c.arity le_top, (h.slots he ht).uc (c.arity+1) le_top,
    (h.safe_pitch he ht G).mem] with hm hs hr
  exact ⟨⟨hm.right, by simpa using hs.right⟩, hr⟩

theorem window : Ev (∀ᶠ z in 𝓝 (e, t), ∀ s ≤ z.2, (p z.1).Audible s) := by
  have hr : Ev (∀ᶠ e' in 𝓝 e, ∀ t ∈ I, (p e').Audible t) :=
    he.localize fun _ he _ => h.audible he
  evt [ht, hr]
  filter_upwards [continuousAt_fst.eventually hr, continuousAt_snd.eventually
    (eventually_mem_set.mpr (h.past.open_set.mem_nhds ht))] with z ha ht s hs
  exact ha _ (h.past.lower hs ht)

theorem germ : Ev (∀ᶠ z in 𝓝 (e, t), (p z.1).Audible z.2) :=
  (h.window he ht).mono fun hg => hg.mono fun _ ha => ha _ le_rfl

theorem via {f : ℋ (𝔓 × ℝ → Prop)}
    (hf : ∀ [Cur] z, (p z.1).Audible z.2 → f z) :
    Ev (∀ᶠ z in 𝓝 (e, t), f z) :=
  (h.germ he ht).mono fun hg => hg.mono hf

/-! #### Trace bounds -/

/-- Symbol estimates for smooth operations on pitch and time.
Time needn't be bounded: fold back to a safe interval. -/
theorem pitch_post {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Pitch c × ℝ → F}
    (hg : COn ⊤ g {z | z.1.Ready})
    (hp : ∀ d, Periodic (ice).data d → ∀ p t, g (p, t+d) = g (p, t)) :
    G.Sym ⊤ (fun z => g ((p z.1).pitch z.2, z.2)) (e, t) 1 1 := by
  obtain ⟨d, hd, hs⟩ := h.ground.fold_pitch (h.safe_pitch he ht G) t
  have hpair := (h.pitch he ht).drift.prodMk ((driftOne G (e, t)).snd.add (.const d))
  exact (hpair.smooth hg hs).congr <|
    hd.mono fun hd => Eventually.of_forall fun _ => (hp _ hd _ _).symm

theorem trace :
    G.Sym ⊤ (fun z => (p z.1).trace j z.2) (e, t) 1 1 :=
  (h.pitch_post he ht (g := fun z => z.1.trace j z.2)
    (fun _ hz => Pitch.Ready.reg_trace hz h.ground.acoustic _)
    (fun _ => pitch_trace_shift)).congr <|
      h.via he ht fun _ ha => ha.trace_eq

theorem error :
    G.Sym ⊤ (fun z => (p z.1).error j z.2) (e, t) 1 1 :=
  (h.pitch_post he ht (g := fun z => z.1.error j z.2)
    (fun _ hz => Pitch.Ready.reg_error hz h.ground.acoustic _)
    (fun _ => pitch_error_shift)).congr <|
      h.via he ht fun _ ha => ha.error_eq h.ground.acoustic

omit he in
theorem trace_zero : Ev ((p 0).trace j t = j.chord.trace j t) := by
  evt [h.audible .zero ht, h.origin] with ha ho
  rw [ha.trace_eq, (h.ground.audible t).trace_eq, ho]

theorem trace_change : Cv ((p e).trace j t - j.chord.trace j t) 0 :=
  (he.delta (f := fun z => (p z.1).trace j z.2)
    (fun _ he => h.trace he ht) (h.trace_zero ht)).cv

theorem safe_trace (G' : Gauge) : G'.Safe (Cfg.arena c) ((p e).trace j t) :=
  h.ground.safe_trace (h.audible he ht) (h.safe_pitch he ht G')

theorem cfg_trace :
    G.Sym ⊤ (fun z => (p z.1).cfg.trace ice (p z.1).voices z.2) (e, t) 1 1 :=
  (h.trace he ht).congr <|
    h.via he ht fun _ ha => ha.cfg_trace

theorem system :
    G.Sym ⊤ (fun z => (p z.1).cfg.system fwd ice z.2) (e, t) 1 1 :=
  ((h.trace he ht).smooth (Cfg.Trace.linear_reg h.ground.acoustic.good)
    (h.safe_trace he ht G)).congr <|
      h.via he ht fun _ ha => ha.cfg_system h.ground.acoustic

theorem system_close :
    Shallow G ((p e).cfg.system fwd ice t - Cfg.Trace.linear fwd (j.chord.trace j t)) := by
  refine he.delta (f := fun z => (p z.1).cfg.system fwd ice z.2)
    (fun _ he => h.system he ht) ?_
  evt [h.audible .zero ht, h.trace_zero ht] with ha hz
  rw [ha.cfg_system h.ground.acoustic, hz]

omit [c.Ready] he in
theorem down {s : ℋ ℝ} (hst : Ev (s ≤ t)) : Ev (s ∈ I) :=
  (hst.and ht).mono fun hs => h.past.lower hs.1 hs.2

/-- Voice stability survives on the whole plot by perturbation
(smallness even in the estimation gauge). -/
theorem stable : Ode.UStable G ((p e).cfg.system fwd ice) t := by
  have hc : Ev (COn 0 ((p e).cfg.system fwd ice) (Iic t)) :=
    Ev.forall_imp.mpr fun s hs =>
      ((h.system he (h.down ht hs)).uc 0 le_top).mono fun hu => hu.right
  exact (h.ground.voice_stable t).perturb hc (fun s hs => h.system_close he (h.down ht hs))

end Concert

/-! ### Arming the trim -/

local notation "τ" => Unit ⊕ Unit

/-- A recommendation to run the trim at price r, to correct a
defect at small scale σ in the tested parameter mask. -/
structure Strike (j : Job c) (G : Gauge) (I : Set ℝ) (p : ℋ (𝔓 → Chord c))
    (e : ℋ (𝔓)) (r : ℋ ℝ) (m : Mask (τ)) (σ : ℋ ℝ) : Prop where
  concert : Concert j G I p
  shallow : Shallow G e
  large : Ev (1 ≤ r)
  tiny : Shallow G σ
  error {t : ℋ ℝ} : Ev (t ∈ I) →
    G.Sym ⊤ (fun z => (p z.1).error j z.2) (e, t) (toll r) σ m.left

def hammer (G : Gauge) (e : ℋ (𝔓)) (t r : ℋ ℝ) (m : Mask (τ)) :
    Dial (𝔓) (τ) :=
  ⟨G, e, t, 1, fun _ _ => r, m⟩

variable {p : ℋ (𝔓 → Chord c)}

namespace Strike

variable {σ : ℋ ℝ} {m : Mask (τ)}
    (h : Strike j G I p e r m σ)
include h

theorem armed (ht : Ev (t ∈ I)) :
    (hammer G e t r m).Armed fwd (fun z => (p z).cfg)
      (fun _ => ice) (fun z => (p z).voices) σ where
  ok := ⟨Ev.all le_rfl, fun _ => .const (h.large.mono fun hr => one_pos.trans_le hr)⟩
  good := h.concert.ground.acoustic.good
  germ := (h.concert.window h.shallow ht).mono fun hg => hg.mono fun _ ha t hs =>
    (ha t hs).cfg_use h.concert.ground.acoustic
  trace := {
    -- Internal regularity, uniformly on the past locally in plot parameters.
    past := by
      obtain ⟨_, hU, hu⟩ := h.shallow.room
      exact .of_local G hU fun _ hz _ hs => h.concert.cfg_trace (hu _ hz) (h.concert.down ht hs)
    sym := fun _ hs =>
      ((h.concert.cfg_trace h.shallow (h.concert.down ht hs)).mask le_top).cost (toll_ge h.large)
  }
  safe _ hs :=
    (h.concert.safe_trace h.shallow (h.concert.down ht hs) _).congr
      ((h.concert.audible h.shallow (h.concert.down ht hs)).mono fun ha => ha.cfg_trace.symm)
  stable := h.concert.stable h.shallow ht
  limit := by simpa [hammer] using h.tiny.dom
  residual _ hs :=
    (h.error (h.concert.down ht hs)).congr <|
      h.concert.via h.shallow (h.concert.down ht hs) fun _ ha =>
        ha.cfg_residual h.concert.ground.acoustic
  tiny := .inl (by simp only [hammer, one_pow, mul_one]; exact fun a => h.tiny a.abs_right)
end Strike

namespace Concert
variable (h : Concert j G I p)
include h

theorem zero_error : Ev (∀ t ∈ I, (p 0).error j t = 0) := by
  refine Ev.forall_imp.mpr fun t ht => ?_
  evt [h.audible .zero ht, h.origin] with ha ho
  rw [ha.error_eq h.ground.acoustic, ho, ← h.ground.key_eq]
  exact h.ground.key_error t

/-- Strike through all orders of both parameters. -/
theorem full (he : Shallow G e) (hr : Tension G r) :
    Strike j G I p e r ⊤ (slack e r) where
  concert := h
  shallow := he
  large := hr.one
  tiny := he.slack_level hr
  error {t} ht := by
    refine (he.difference hr (f := fun z => (p z.1).error j z.2)
      (fun _ he => h.error he ht)).congr ?_
    evt [ht, h.zero_error] with ht hz
    filter_upwards [continuousAt_snd.eventually
      (eventually_mem_set.mpr (h.past.open_set.mem_nhds ht))] with z hz'
    rw [hz _ hz', sub_zero]
end Concert

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
