module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailTuneInput
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BookAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailPlacid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.TrimAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Petal

/-!
# Running the trim: regular lane preserved

For our two-variable plot with regular metric (the 'low' plot), we trim to
make the slot equation exact (the 'high' plot). Estimates are on the same
tiny parameter neighborhood as in TuneInput, the same time set, same gauge.
We also give classical past regularity and Taylor coefficient preservation
through any tick rectangle where the formal slot equation holds.

Proof guide:

* `Concert.trimmed_slots` and `.trimmed_metric` release the
  overpriced plot derivatives to get full bounds. Thus we can
  play `Concert` again (`Score.high`), using preservation at tick
  zero for the station condition.
* `Scorecard.high_slots_tc` and `.high_metric_tc` preserve a rectangle
  of Taylor coefficients: input error zero through that rectangle,
  so trim change also zero through it.
* `Scorecard.record_high` reads off note coefficients too. Its test
  `Hit` specializes to recordings within the preserved rectangle
  (`high_records`), but can even be used to *assign* the next tick
  (`Reply` file).
* `Tempo.high_period`, `.high_past` for preserving time symmetry
  where applicable, and lemmas extracting this rhythm for Taylor
  coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
@[expose] public section
noncomputable section

open Tail Veil ER Wedge Cyl Filter Topology Set
open scoped Accelerate

variable {G : Gauge} {I : Set ℝ} {c : Source.Config} {j : Job c}

local notation "𝔓" => ℝ × ℝ
local notation "v" => j.root.v
local notation "frost" => j.base.par.base

namespace Chord

variable (j) (q : Chord c)

theorem trim_profile : (q.trim j).profile = q.profile := by unfold trim; rfl

theorem trim_slots : (q.trim j).slots = (q.cfg.trim v).slots v frost := by unfold trim; rfl

theorem trim_pose : (q.trim j).pose = q.pose := q.cfg.pose_trim v

theorem trim_psi : (q.trim j).psi = q.psi := congrArg Source.unchart (trim_pose ..)

theorem trim_metric (x) :
    (q.trim j).metric x = q.metric x + pullSym (jac q.phi x) ((q.cfg.correction v).rem x) := by
  unfold trim
  rw [pullSym_apply]
  rfl

/-- The trim enforces the velocity equation; we also retain the
reading hypotheses in configuration space, useful to transport
the temporal behavior. -/
structure Resolved (t : ℝ) : Prop where
  reads : (q.cfg.trim v).Reads v frost t
  usable : Source.Usable c.arity frost (q.trim j).lab v t ((q.trim j).slots t)
  velocity : HasDerivAt (q.trim j).slots (((q.trim j).play j).velocity t) t

variable {q} {t : ℝ}

theorem Audible.trim_lab (h : q.Audible t) :
    (q.trim j).lab =ᶠ[𝓝 ((q.trim j).event t)] (q.cfg.trim v).lab := by
  rw [event, trim_pose]
  filter_upwards [h.cfg_germ, h.undo] with y he hu
  rw [lab_eq, trim_psi, trim_metric, map_add, hu.2,
    ← lab_eq, ← he, Cfg.lab, Cfg.lab, Cfg.back_trim]
  rfl

theorem Audible.resolved (h : q.Audible t)
    (hu : Source.Usable c.arity frost (q.cfg.trim v).lab v t ((q.cfg.trim v).slots v frost t))
    (hd : HasDerivAt ((q.cfg.trim v).slots v frost)
      (Source.velocity frost (q.cfg.trim v).lab v t ((q.cfg.trim v).slots v frost t)) t) :
    q.Resolved j t := by
  have hr : (q.cfg.trim v).Reads v frost t := hu.change _
  rw [← trim_slots] at hu hd
  obtain ⟨hu, hv⟩ := use_congr hu (h.trim_lab j)
  refine ⟨hr, hu, ?_⟩
  change HasDerivAt _ (Source.velocity frost (q.trim j).lab v t ((q.trim j).slots t)) _
  rwa [hv]

end Chord

/-! ### The chart Jacobian -/

variable {p : ℋ (𝔓 → Chord c)} {e : ℋ (𝔓)} {x : ℋ Pt} {t : ℋ ℝ}

namespace Concert
variable [c.Ready] (h : Concert j G I p) (he : Shallow G e)
include h he

theorem pose_safe (ht : Ev (t ∈ I)) (G' : Gauge) :
    G'.Safe {z | Source.Pose.Valid z} ((p e).slots t).pose :=
  (h.safe_trace he ht G').map (f := fun z => z.1.1.1) (by fun_prop) (fun _ ha => ha.1)

theorem jacobian (hx : Ev (x 0 ∈ I)) :
    G.Sym ⊤ (fun z => jac (p z.1).phi z.2) (e, x) 1 1 :=
  (Petal.Ride.slots (M := ⊤) (h.slots he hx) (h.pose_safe he hx _)).jac_phi
end Concert

/-! ### Change estimates -/

variable [c.Ready]

namespace Strike
variable {r σ : ℋ ℝ} {m}
    (h : Strike j G I p e r m σ)
include h

theorem slots (ht : Ev (t ∈ I)) :
    G.Sym ⊤ (fun z => ((p z.1).trim j).slots z.2 - (p z.1).slots z.2)
      (e, t) (toll r) σ m.left := by
  have h' := (h.armed ht).trim.change.sym _ (Ev.all le_rfl)
  simp_rw [Chord.trim_slots]
  simpa only [hammer, one_pow, mul_one] using! h'.fst

theorem metric (hx : Ev (x 0 ∈ I)) :
    G.Sym ⊤ (fun z => ((p z.1).trim j).metric z.2 - (p z.1).metric z.2)
      (e, x) (toll r) σ m.left := by
  have h' := (h.armed hx).trim.correction x (Ev.all le_rfl)
  simp_rw [Chord.trim_metric, add_sub_cancel_left]
  refine Petal.carry ?_ (((h.concert.jacobian h.shallow hx).mask le_top).cost (toll_ge h.large))
  simpa only [hammer, one_pow, mul_one] using! h'
end Strike

namespace Concert
variable (h : Concert j G I p)
include h

theorem trimmed_slots (he : Shallow G e) (ht : Ev (t ∈ I)) :
    G.Sym ⊤ (fun z => ((p z.1).trim j).slots z.2) (e, t) 1 1 :=
  he.transfer (h.slots he ht) fun _ hr => (h.full he hr).slots ht

theorem trimmed_metric (he : Shallow G e) (hx : Ev (x 0 ∈ I)) :
    G.Sym ⊤ (fun z => ((p z.1).trim j).metric z.2) (e, x) 1 1 :=
  he.transfer (h.metric he hx) fun _ hr => (h.full he hr).metric hx

theorem closes (he : Shallow G e) (ht : Ev (t ∈ I)) :
    Ev ((p e).Resolved j t) := by
  obtain ⟨_, hr⟩ := tension G
  have ha := ((h.full he hr).armed ht).trim
  evt [ha.primed.germ, ha.germ, h.audible he ht] with hu hd ha
  exact ha.resolved j (hu.self_of_nhds _ le_rfl) (hd.self_of_nhds _ le_rfl)

theorem resolves (he : Shallow G e) :
    Ev (∀ᶠ e' in 𝓝 e, ∀ t ∈ I, (p e').Resolved j t) :=
  he.localize fun _ he _ => h.closes he
end Concert

/-! ### Tick masks and symbol estimates

We will re-use the change estimates with price 1, mask the tick
rectangle, size ZERO (see `Scorecard.grid`). Here we give both
directions of the resulting exactness principle. By `grid_sym`,
if all Taylor coefficients through z vanish as functions, the
corresponding size is zero. By `exact_tc`, if a difference has this
zero bound then the corresponding Taylor coefficients agree.
-/

namespace Tick

attribute [local instance high] instBEqOfDecidableEq

/-- Derivative mask of the rectangle of Taylor coefficients through `z`. -/
def grid (z : Tick) : Mask Dir where
  words := {w | w.count (.inl ()) ≤ z.n ∧ w.count (.inr ()) ≤ z.δ.toNat}
  nil' := by simp
  sub' h hw := ⟨(h.count_le _).trans hw.1, (h.count_le _).trans hw.2⟩
  perm' h hw := ⟨(h.count_eq _).ge.trans hw.1, (h.count_eq _).ge.trans hw.2⟩

theorem word_mem {z t : Tick} : t.word ∈ z.grid ↔ t ≤ z := by
  change (_ ≤ _ ∧ _ ≤ _) ↔ _
  simp [word, le_toNat, List.count_replicate]

theorem exists_perm {z : Tick} {w} (hw : w ∈ z.grid) :
    ∃ t ≤ z, w.Perm t.word := by
  have hi : w.count (Sum.inr ()) ≤ 1 := hw.2.trans (by cases z.δ <;> decide)
  let t : Tick := ⟨w.count (Sum.inl ()), w.count (Sum.inr ()) == 1⟩
  have ht : t.δ.toNat = w.count (Sum.inr ()) := by
    unfold t
    interval_cases w.count (Sum.inr ()) <;> rfl
  refine ⟨t, le_toNat.mpr ⟨hw.1, ht.symm ▸ hw.2⟩, List.perm_iff_count.mpr ?_⟩
  rintro (_|_) <;> simp [word, ht, List.count_replicate, show t.n = w.count (.inl ()) from rfl]
end Tick

section
variable {X F ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {y : ℋ X} {f : ℋ (𝔓 × X → F)}
    {z : Tick}

private lemma grid_zero {w} (hp : List.Perm w z.word)
    {g : 𝔓 × X → F} {x : X} (hx : CAt w.length g (0, x)) :
    pds (w.map Sum.inl) g (0, x) = 0 ↔ plotCoeff z (fun e => g (e, x)) = 0 := by
  rw [← pds_left _ hx, pds_perm hp hx.left, plotCoeff, smul_eq_zero, or_iff_right]
  positivity

private theorem grid_sym (hu : UCAt ⊤ f (0, y))
    (hf : ∀ l ≤ z, Ev (∀ x, plotCoeff l (fun e => f (e, x)) = 0)) :
    G.Sym ⊤ f (0, y) (Sum.elim 1 1) 0 z.grid.left := by
  refine Gauge.sym_of_slices hu fun w hw => Gauge.Sym.zero.congr ?_
  obtain ⟨l, hl, hp⟩ := Tick.exists_perm hw
  evt [hu w.length le_top, hf l hl] with hu hf
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hu.ev_nat] with x hx
  exact (grid_zero hp hx).mpr (hf x)

private theorem exact_tc {x : X} {f g : 𝔓 × X → F}
    (hb : ordinary.Sym ⊤ (fun a => f a - g a) (0, x) (Sum.elim 1 1) 0 z.grid.left)
    (hf : CAt ⊤ f (0, x)) (hg : CAt ⊤ g (0, x)) :
    plotCoeff z (fun e => f (e, x)) = plotCoeff z (fun e => g (e, x)) := by
  rw [← sub_eq_zero, ← plotCoeff_sub z hf.left hg.left]
  apply (grid_zero (.refl _) (CAt.lower (hf.sub hg) le_top)).mp
  by_contra hn
  have h := (hb.slice_left _ (Tick.word_mem.mpr le_rfl)).val.norm
  simpa using h.ne_of_ne (Ev.all (norm_ne_zero_iff.mpr hn))
end

/-! ### Consequences on a scorecard -/

namespace Scorecard
variable {b : Logbook c} (h : Scorecard j b)
include h

theorem resolves (t : ℝ) :
    ∀ᶠ e in 𝓝 0, ∀ t' < t, (b.low j e).Resolved j t' :=
  Ev.const_iff.mp ((h.score t).concert.resolves .zero)

theorem high_error (t : ℝ) :
    ∀ᶠ e in 𝓝 0, (b.high j e).error j t = 0 :=
  (h.resolves (t+1)).mono fun _ he =>
    sub_eq_zero.mpr (he _ (lt_add_one _)).velocity.deriv

theorem high_slots (t : ℝ) :
    CAt ⊤ (fun z => (b.high j z.1).slots z.2) (0, t) :=
  ((h.score (t+1)).concert.trimmed_slots .zero (Ev.all (mem_Iio.mpr (lt_add_one _)))).uc.cAt

theorem high_metric (x : Pt) :
    CAt ⊤ (fun z => (b.high j z.1).metric z.2) (0, x) :=
  ((h.score (x 0+1)).concert.trimmed_metric .zero (Ev.all (mem_Iio.mpr (lt_add_one _)))).uc.cAt

omit [c.Ready] in
theorem high_flip (a y) : b.high j (-a, y) = b.high j (a, y) :=
  congrArg (Chord.trim j) (h.flip a y)

variable {z : Tick} (hs : ∀ i ≤ z, b.error j i = 0)
include hs

private theorem grid (l) :
    Strike j ordinary (Iio l) (b.low j) 0 1 z.grid 0 where
  concert := (h.score l).concert
  shallow := .zero
  large := Ev.all le_rfl
  tiny := .zero
  error ht :=
    grid_sym ((h.score l).concert.error .zero ht).uc fun i hi =>
      Ev.all fun t => (h.tc_error i t).trans (congrFun (hs _ hi) _)

theorem high_slots_tc (t : ℝ) :
    plotCoeff z (fun e => (b.high j e).slots t) = b.slots z t :=
  (exact_tc
    ((h.grid hs (t+1)).slots (Ev.all (mem_Iio.mpr (lt_add_one t))))
    (h.high_slots t) (h.slots 0 t)).trans
    (Book.plotCoeff_eval_at h.ok.slots _ _)

theorem high_metric_tc (x : Pt) :
    plotCoeff z (fun e => (b.high j e).metric x) = b.basement j z x :=
  (exact_tc
    ((h.grid hs (x 0+1)).metric (Ev.all (mem_Iio.mpr (lt_add_one (x 0)))))
    (h.high_metric x) (h.reg 0 x)).trans
    (Book.plotCoeff_eval_at h.basement _ _)

omit hs

theorem error_zero : ∀ i ≤ (0 : Tick), b.error j i = 0 := by
  intro i hi
  obtain rfl := Tick.le_zero.mp hi
  funext t
  have he := ((h.readable 0).error t).quiet (by simp)
  rw [he, ite_eq_left rfl, h.chord, h.ground.key_error]
  rfl

theorem high_origin : b.high j 0 = j.chord.under j := by
  have hl : b.high j 0 = (b.chord 0).under j :=
    Prod.ext (funext fun x => by simpa using! h.high_metric_tc h.error_zero x)
      (Prod.ext (funext fun t => by simpa using! h.high_slots_tc h.error_zero t)
        ((b.low j 0).trim_profile j |>.trans (Book.eval_origin _)))
  rw [hl, h.chord]

/-- A chord records one tick of the high plot. For the metric, agreement
is only tested near the axis from below! -/
structure Hit (b : Logbook c) (j : Job c) (z : Tick) (q : Chord c) : Prop where
  metric (t : ℝ) : q.metric =ᶠ[𝓝[j.D.core ∩ j.D.punct] (X.cons t focus)]
    fun y => plotCoeff z (fun e => (b.high j e).metric y)
  slots (t : ℝ) : q.slots t = plotCoeff z (fun e => (b.high j e).slots t)
  profile : q.profile = b.profile z

/-- Sufficient to read all cusp and column TC, also usable when
only the top tick chord is being changed. -/
theorem record_high {q : Tick → Chord c}
    (hq : q 0 = j.chord) (he : ∀ i ≤ z, Hit b j i (q i)) :
    Records j z q (b.high j) := by
  have hp (t) : Expansion z (fun i => j.key t (q i)) (fun e => (b.high j e).pitch t) :=
    (tape_expansion (h.high_metric _) z c.arity (h.ground.acoustic.dense t)
      (fun i hi => (he i hi).metric t)).prod
    (tape_expansion (h.high_slots _) z _ (by simp) (fun i hi => .of_forall (he i hi).slots))
  refine ⟨h.ground.acoustic, fun _ => Chord.ev_tuned ((h.high_metric _).lower le_top)
    ((h.high_slots _).lower le_top), hq.symm ▸ h.ground.key_ready, fun x => (hp (x 0)).prod ?_⟩
  unfold Logbook.high
  simp_rw [Chord.trim_profile]
  have hk := ((h.records z).note x).clm (.snd ..)
  exact hk.matchTo fun i hi => congrArg (Chord.hear j x) (he i hi).profile.symm

include hs

theorem hit : Hit b j z (b.chord z) := by
  refine ⟨fun t => ?_, fun _ => (h.high_slots_tc hs _).symm, rfl⟩
  simp_rw [h.high_metric_tc hs]
  exact (eventually_mem_set.mpr self_mem_nhdsWithin).mono
    fun _ hy => (h.ground.core_agrees _ hy).symm

theorem high_records : Records j z b.chord (b.high j) :=
  h.record_high h.chord fun _ hi => h.hit (fun _ hx => hs _ (hx.trans hi))

theorem high_cusp_tc (x) :
    plotCoeff z (fun e => (b.high j e).cusp j x) = b.cusp j z x :=
  ((h.high_records hs).cusp x).unique ((h.readable z).cusp x)

omit hs in
/-- Through any tick attained with either plot:
pitch columns read the formal column coefficients. -/
theorem column_tc {p : 𝔓 → Chord c} (hp : Records j z b.chord p)
    (n : ℤ) (t : ℝ) :
    ColumnTC j b z n t (fun e => ((p e).pitch (j.now n t)).cols j t) := by
  have r := (h.readable z).column n t
  have g := hp.pitch (j.now n t)
  exact ⟨g.reg.thenPost (r.post g), r.read g, fun ho => r.odd ho fun _ _ => h.chord_ok.2 _⟩

theorem high_column_tc (n : ℤ) (t : ℝ) :
    ColumnTC j b z n t (fun e => Pulse.echoCol j (b.high j e) n t) := by
  have r := h.high_records hs
  have g := h.column_tc r n t
  have a := (r.raises (j.now n t) t).symm
  exact ⟨g.reg.congr a, (plotCoeff_congr z a).trans g.tc, g.odd⟩

omit hs

theorem high_silent (hb : ∀ i, i ≠ 0 → b.chord i = 0) (e) :
    b.high j e = j.chord.under j := by
  rw [← h.high_origin]
  unfold Logbook.high
  rw [h.low_silent hb, h.low_silent hb]
end Scorecard

namespace Score
variable {b : ℋ (Logbook c)} (h : Score j G I b)
include h

theorem high : Concert j G I (b.high j) where
  past := h.concert.past
  ground := h.ground
  origin := by
    evt [h.card] with hc
    funext t
    rw [hc.high_origin, ← hc.origin, hc.base_pitch]
  slots := h.concert.trimmed_slots
  metric := h.concert.trimmed_metric

/-- Also, the high slots are C∞ (eventually) as a function of time.
To get this from the trim input `armed`, we have to check C∞ for the
trace. Use that these low pitches actually come from scorecards. -/
theorem high_slots (he : Shallow G e) (ht : Ev (t ∈ I)) :
    Ev (CAt ⊤ (b.high j e).slots t) := by
  obtain ⟨_, hr⟩ := tension G
  have ha := ((h.concert.full he hr).armed ht).smooth
  simp_rw [Logbook.high, Chord.trim_slots]
  refine (ha ?_).mono fun h => h.1
  evt [h.card, h.concert.germ he ht] with hc hg
  let q := b.low j e
  have hh : CAt ⊤ q.pitch t := by
    have ha := (hc.reg e (X.cons t focus)).right.tape c.arity (l := ⊤) le_top
    exact (ha.comp (f := fun t => X.cons t focus) _ (by fun_prop)).prodMk
      ((hc.slots e t).right.tape _ le_top)
  refine (CAt.thenPost (hh.prodMk contDiffAt_id)
    (hg.self_of_nhds.ready.reg_trace hc.ground.acoustic t)).congr_of_eventuallyEq ?_
  have hg' : ∀ᶠ t in 𝓝 t, q.Audible t :=
    (continuousAt_const.prodMk continuousAt_id).eventually hg
  exact hg'.mono fun _ ha => ha.cfg_trace.trans ha.trace_eq
end Score

/-! ### Time rhythm of the high plot -/

namespace Chord
variable {q r : Chord c} {d T : ℝ}

omit [c.Ready] in
theorem Shift.trim_period (h : Shift q r d (Iio T))
    (hd : Cyl.Periodic (frost).data d)
    (hu : ∀ t < T, q.Resolved j t) :
    Shift (q.trim j) (r.trim j) d (Iio T) := by
  have hg : Cfg.Shift T d q.cfg r.cfg := by
    refine ⟨fun t ht => congrArg Prod.fst (h.slots ht), fun x hx => ?_⟩
    change r.lab (r.phi _) = _
    rw [h.phi hx]
    exact h.lab (by rwa [Chord.phi, Source.chart_time])
  refine ⟨isOpen_Iio, ?_, ?_⟩
  · rw [trim_slots, trim_slots]
    intro t ht
    exact (hg.trim v).slots (fun z _ => hd z)
      (fun t ht => (hu t ht).reads) _ ht
  · intro x hx
    rw [trim_metric, trim_metric, h.metric hx, h.jac_phi hx, (hg.correction v).rem x hx]
end Chord

namespace Tempo
variable {pin : Bool} {b : Logbook c} {e : 𝔓}

theorem high_period (h : Tempo j pin b) (hc : Scorecard j b)
    (he : pin = false ∨ e.2 = 0) {T}
    (hu : ∀ t < T, (b.low j e).Resolved j t) :
    Chord.Shift (b.high j e) (b.high j e) j.root.L (Iio T) :=
  ((h.periodic hc he).shift isOpen_Iio).trim_period hc.ground.data_periodic hu

theorem high_periodic (h : Tempo j pin b) (hc : Scorecard j b)
    (he : pin = false ∨ e.2 = 0)
    (hu : ∀ t, (b.low j e).Resolved j t) :
    (b.high j e).Periodic j :=
  ⟨fun _ => (h.high_period hc he (fun t _ => hu t)).metric (mem_Iio.mpr (lt_add_one _)),
   fun _ => (h.high_period hc he (fun t _ => hu t)).slots (mem_Iio.mpr (lt_add_one _))⟩

omit [c.Ready] in
theorem low_past (h : Tempo j true b) (hc : Scorecard j b) (e : 𝔓) :
    Chord.Shift (b.low j (e.1, 0)) (b.low j e) 0 (Iio 0) := by
  have hp := h.past hc e
  refine ⟨isOpen_Iio, ?_, ?_⟩
  · intro t ht
    rw [add_zero]
    exact sub_eq_zero.mp (hp.slots t (mem_Iio.mp ht).le)
  · intro x hx
    rw [X.cons_zero_zero, add_zero]
    exact sub_eq_zero.mp (hp.metric x (mem_Iio.mp hx).le)

omit [c.Ready] in
theorem high_past (h : Tempo j true b) (hc : Scorecard j b)
    (hu : ∀ t < 0, (b.low j (e.1, 0)).Resolved j t) :
    Chord.Shift (b.high j (e.1, 0)) (b.high j e) 0 (Iio 0) :=
  (h.low_past hc e).trim_period (by intro; simp) hu

omit [c.Ready] in
theorem high_profile_past (h : Tempo j true b) (hc : Scorecard j b) (e : 𝔓) :
    (b.high j e).profile = (b.high j (e.1, 0)).profile := by
  rw [Logbook.high, Logbook.high, Chord.trim_profile, Chord.trim_profile]
  exact sub_eq_zero.mp (h.past hc e).profile
end Tempo

/-! ### Helpers for reading this rhythm -/

theorem along_primal :
    Tendsto (fun e : 𝔓 => (e.1, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
  continuousAt_fst.prodMk continuousAt_const

omit [c.Ready] in
/-- Extend a past equality to time zero (even for the pitch, not
just the raw values). Use with either the low or the high plot. -/
theorem past_close {p : 𝔓 → Chord c} {x : Pt} (hx : x 0 ≤ 0)
    (h : Concert j ordinary (Iio 1) p)
    (he : ∀ᶠ e in 𝓝 0, Chord.Shift (p (e.1, 0)) (p e) 0 (Iio 0)) :
    ∀ᶠ e in 𝓝 0, (p e).metric x = (p (e.1, 0)).metric x ∧
      (p e).pitch (x 0) = (p (e.1, 0)).pitch (x 0) := by
  let f := fun z : 𝔓 × ℝ => ((p z.1).metric (X.cons z.2 (X.tail x)), (p z.1).pitch z.2)
  have hf : CAt ⊤ f (0, x 0) := by
    have hx : Ev (x 0 ∈ Iio 1) := Ev.all (hx.trans_lt zero_lt_one)
    refine ContDiffAt.prodMk ?_ (h.pitch .zero hx).uc.cAt
    refine CAt.chain (k := ⊤) (f := fun z : 𝔓 × ℝ => (z.1, X.cons z.2 (X.tail x)))
      (g := fun z => (p z.1).metric z.2) ?_ (by unfold CAt; fun_prop)
    simpa using (h.metric .zero hx).uc.cAt
  have hc : ∀ᶠ e in 𝓝 0, ContinuousAt (fun t => f (e, t)) (x 0) :=
    ((continuousAt_id.prodMk continuousAt_const).eventually
      ((hf.lower (show 1 ≤ _ from le_top)).ev (by decide))).mono fun _ hh =>
        hh.right.continuousAt
  filter_upwards [hc, along_primal.eventually hc, he] with e hc hc' hs
  have hm : ∃ᶠ t in 𝓝 (x 0), t ∈ Iio 0 := mem_closure_iff_frequently.mp (by rwa [closure_Iio])
  have ht := tendsto_nhds_unique_of_frequently_eq hc hc' (hm.mono fun t ht => by
    have : X.cons t (X.tail x) 0 ∈ Iio 0 := by simpa
    exact Prod.ext (by simpa using hs.metric this) (by simpa using hs.pitch ht))
  simpa [f] using ht

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : 𝔓 → F} {pin : Bool} {z : Tick}

private theorem primal_tc (hf : CAt ⊤ f 0) :
    plotCoeff z (fun e => f (e.1, 0)) =
      if z.δ then 0 else plotCoeff z f := by
  cases hz : z.δ <;> simpa [Tick.mono, hz] using plotCoeff_scale z (1, 0) hf

/-- An echo identity (on the horizontal axis in case of a pin)
gives coefficient identities for all ticks with periodic rhythm. -/
theorem echo_tc (hf : CAt ⊤ f 0) (hg : CAt ⊤ g 0)
    (hz : (pin && z.δ) = false)
    (he : ∀ᶠ e in 𝓝 0, pin = false ∨ e.2 = 0 → f e = g e) :
    plotCoeff z f = plotCoeff z g := by
  cases pin
  · exact plotCoeff_congr z (he.mono fun _ h => h (.inl rfl))
  · have hz : z.δ ≠ true := by simpa using hz
    simpa only [primal_tc hf, primal_tc hg, ite_eq_right hz] using
      plotCoeff_congr z ((along_primal.eventually he).mono fun _ h => h (.inr rfl))

/-- If the vertical dial is silent in the past, there are no
variation coefficients there in any degree. -/
theorem past_tc (hf : CAt ⊤ f 0) (hz : z.δ = true)
    (he : ∀ᶠ e in 𝓝 0, f e = f (e.1, 0)) : plotCoeff z f = 0 := by
  rw [plotCoeff_congr z he, primal_tc hf, ite_eq_left hz]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
