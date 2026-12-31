module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem.SecondTailShallows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Channels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTubeLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Punct

/-!
# Readings and echoes for the finished plot

Part of the implementation of `Finish`, [V] H6.

* Geometry: sensors still listen inside, away from the axis.
* Exact readings: patches not affected by pruning. Same frozen
  settings as the raw plot (germ-wise in plot parameter). Thus
  away from the axis the residual is unchanged.
* Regularity: acceleration through `y` derivative.
* Replay: if one metric agrees with another on the arena,
  the same for accelerations. Also for comparing across echoes;
  or just at negative times.
* Exact periodicity, and behavior in the past for pins.
* Inputs to `Graft` and their renormalization law (`Speed.test`).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem

set_option autoImplicit false

noncomputable section

@[expose] public section
open scoped Source.Config
open Set Filter Topology ER Wedge Tail Aug Petal Cyl Veil Gauge
open Function (uncurry)
open scoped Accelerate

variable {c : Source.Config} {j : Job c} {v : j.Venue}
variable {pin : Bool} {n : ℕ} {K : Scale}
open Booth

/-! ### Sensor geometry -/

/-- Shares the job stage, with global periodic charts. The sensors
still read inside, despite the trimming and altered axis. -/
structure BoothOK (j : Job c) (p : Play c) : Prop where
  base : Base j
  stage : p.toStage = j.base.toStage
  charts : p.Charts ⊤
  listens : ∀ x ∈ patch j, p.psi x ∈ interior j.arena

variable [c.Ready]

theorem BoothOK.settings {p : Play c} (b : BoothOK j p) : p.Settings := by
  refine b.base.settings.of_patch b.stage ?_
  intro x hx
  have a := b.listens x ⟨0, x, hx, (j.echo_zero _).symm⟩
  rw [b.charts.inside_iff, b.stage]
  exact ⟨b.base.window hx, b.base.inArena_iff.mp a⟩

variable {x : ℋ Pt} {r : ℋ Cut} {d : ℋ (Plan v pin n K.val)}
local notation "k" => K.val
open Graft (dot)

namespace Good

variable (g : Good K d)
include g

lemma hears (hx : Ev (x ∈ patch j)) :
    Ev (Source.unchart (d.pose 0) x ∈ interior j.arena) := by
  obtain ⟨i, y, hy, h⟩ := g.base.sweep_patch hx
  exact (g.sweep h).2.1.interior (fun m _ => j.echo_arena g.base.deck m) (g.base.psi_arena hy)

lemma booth (r : ℋ Cut) : Ev (BoothOK j (d.q r 0)) := by
  have h : Ev (∀ x ∈ patch j, Source.unchart (d.pose 0) x ∈ interior j.arena) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr g.hears
  have v : Ev (∀ t, (d.pose 0 t).Valid) := Ev.forall_iff.mpr fun t => (g.pose t).mem
  evt [h, v, g.settle.periodic, g.settle.smooth] with h v u s
  refine ⟨g.base, rfl, ⟨v, fun t => ?_, fun t => ?_⟩, h⟩
  · exact (s t trivial).fst.fst
  · exact congrArg Source.Slots.pose (u.1.slots t)

lemma patch_far (hx : Ev (x ∈ patch j)) : ¬ near (Source.unchart (d.pose 0) x) := by
  intro e
  have hu := g.hush ((g.hears hx).mono fun h => (interior_subset h).1) e
  have h : Ev False := by
    evt [hu, hx, (g.pose (x 0)).mem] with u hx b
    have eq : (d.lab 0).phi (Source.unchart (d.pose 0) x) = x := Source.chart_unchart b
    rw [eq] at u
    exact u.self_of_nhds.1 hx
  simp at h

end Good

/-! ### Exact readings for the final plot -/

lemma lab_ext {s s' : Frozen} (e : lab s = lab s') : s = s' := by
  have a (x) := Prod.mk.inj (congrFun e x)
  cases s; cases s'
  congr 1 <;> funext x
  · exact (a x).1
  · exact (Prod.mk.inj (a x).2).1
  · exact (Prod.mk.inj (a x).2).2

/-- Wave jet shared by `acc` and `force`. Lab points. -/
abbrev feet {c : Source.Config} (p : Play c) := p.frozen.input p.g

omit [c.Ready] in
lemma beam_eq (p : Play c) (x : Pt) : p.law.F p.g x = Inp.localF (feet p x) := rfl

def touchValue (r : Target) (x : Pt) (u : Inp ℝ) :=
  r.acc x + u.linF u.u u.r (r.frozen.input 0 x)

omit [c.Ready] in
lemma touch_eq (p : Play c) (r : Target) (x : Pt) :
    r.force p x = touchValue r x (feet p x) := rfl

namespace Smart

variable (h : Smart K d r)
include h

lemma lab_raw {u : ℋ Pt} (e : Ev ((d.q r 0).psi u = x)) (p : Point j x) (hf : ¬ near x) :
    Ev (GermAt u (fun y => (d.q r y).g) (fun y => (d.raw y).g)) := by
  have w := h.toGood.ride (u 0) (P := ⊤)
  evt [e, h.raw_eq p hf, (w.psi (x := u)).uc.continuous, h.toGood.same_pose]
    with e he c hv
  have t : Tendsto (fun z : ℝ × Pt => (z.1, (d.q r z.1).psi z.2))
      (𝓝 (0, u)) (𝓝 (0, x)) := by rw [← e]; exact continuousAt_fst.prodMk c
  filter_upwards [t.eventually he] with z hz
  change pullTen (d.q r z.1).psi (d.field r z.1) z.2 =
    pullTen (d.raw z.1).psi (d.m.metric z.1) z.2
  have e : (d.raw z.1).psi = (d.q r z.1).psi := congrArg Source.unchart (hv _)
  rw [e, carryTensor_eq, carryTensor_eq]
  exact congrArg _ hz

lemma dial : Ev (∀ x, GermAt x
    (fun y => lab (d.q r y).frozen) (fun y => lab (d.raw y).frozen)) := by
  have a : Ev (∀ x ∈ patch j, GermAt x (fun y => (d.q r y).g) (fun y => (d.raw y).g)) :=
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => h.lab_raw (Ev.all rfl)
      ⟨h.ground, (h.toGood.hears hx).mono fun e => interior_subset e⟩ (h.toGood.patch_far hx)
  evt [a] with a
  exact fun _ => h.toGood.base.echoes isLowerSet_univ (fun x hx _ => a x hx) trivial

lemma frozen : Ev ((d.q r 0).frozen = (d.raw 0).frozen) := by
  evt [h.dial] with a
  exact lab_ext (funext fun x => (a x).localize.self_of_nhds.eq_of_nhds)

lemma residual_far (p : Point j x) (hf : ¬ near x) :
    Ev (uncurry (residual d.r k (d.q r)) =ᶠ[𝓝 (0, x)] uncurry (d.m.error j k d.r)) := by
  have w := h.toGood.ride (x 0) (P := ⊤)
  have e := h.lab_raw (u := (d.q r 0).phi x)
    (by evt [h.toGood.booth r] with b; exact b.charts.psi_phi x) p hf
  evt [e, (w.phi (x := x)).uc.continuous, h.dial, h.toGood.same_pose] with e c a s
  have t : ContinuousAt (fun z : ℝ × Pt => (z.1, (d.q r z.1).phi z.2)) (0, x) :=
    continuousAt_fst.prodMk c
  filter_upwards [t.eventually e.localize, t.eventually (a _).localize] with z he ha
  have step : feet (d.q r z.1) ((d.q r z.1).phi z.2) =
      feet (d.raw z.1) ((d.q r z.1).phi z.2) :=
    Frozen.input_congr_at he (data_eq ha)
  have shift : (d.raw z.1).phi = (d.q r z.1).phi := congrArg Source.chart (s _)
  change residual d.r k (d.q r) z.1 z.2 = residual d.r k d.raw z.1 z.2
  simp only [residual, Pi.sub_apply, Function.comp_apply, beam_eq, Pi.smul_apply, touch_eq]
  rw [shift, step]

lemma fog (p : Point j x) : Fog c K x (residual d.r k (d.q r)) := by
  by_cases hc : near x
  · exact h.fog_near p hc
  refine Fog.congr ?_ (h.residual_far p hc)
  intro a
  obtain ⟨e, f⟩ := h.toGood.baked p (fun hd => hc (p.close (Point.cv_deep hd))) a
  exact ⟨e.lower le_top, f.lower le_top⟩

end Smart

/-! ### Regularity of readings -/

/-- The properties of a single plot needed in the wave argument:
good sensor geometry; joint metric regularity at the center parameter,
at every lab point over the wedge; temporality there; moving chart. -/
structure Studio (j : Job c) (q : ℝ → Play c) : Prop where
  booth : BoothOK j (q 0)
  stage (y : ℝ) : (q y).toStage = j.base.toStage
  field (x : Pt) (_ : x ∈ j.D.wedge) :
    CAt (floorLevel c) (fun z => (q z.1).g z.2) (0, (q 0).phi x)
  map (x : Pt) : CAt 1 (fun z => (q z.1).phi z.2) (0, x)
  timed (x : Pt) (_ : x ∈ j.D.wedge) : (q 0).G x ∈ Timed

theorem Smart.studio (h : Smart K d r) : Ev (Studio j (d.q r)) := by
  have b := h.toGood.booth r
  have m : Ev (∀ x : Pt, CAt 1 (fun z => (d.q r z.1).phi z.2) (0, x)) := by
    refine Ev.forall_iff.mpr fun x => ?_
    exact ((h.toGood.ride _ (P := ⊤)).phi (x := x)).uc 1 le_top
  have f : Ev (∀ x ∈ j.D.wedge,
      CAt (floorLevel c) (fun z => (d.q r z.1).g z.2) (0, (d.q r 0).phi x)) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    let u : ℋ Pt := (d.q r 0).phi x
    have w := h.toGood.ride (u 0) (P := ⊤)
    evt [b, h.AL_c hx, (w.psi (x := u)).uc (floorLevel c) le_top,
      w.valid_germ (x := u)] with b a m v
    have e := b.charts.psi_phi x
    rw [← e] at a
    apply (a.chain (f := fun z => (z.1, (d.q r z.1).psi z.2)) (contDiffAt_fst.prodMk m)).congr
    filter_upwards [v] with z vz
    simp only [Play.G, Play.phi, Play.psi, Function.comp_apply]
    rw [Source.chart_unchart (show ((d.q r z.1).pose (z.2 0)).Valid from vz)]
  have a : Ev (∀ x ∈ j.D.wedge, (d.q r 0).G x ∈ Timed) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr h.temporal
  evt [b, m, f, a] with b m f a
  exact ⟨b, fun _ => rfl, f, m, a⟩

lemma touch_c {x : Pt} {a : Target} (ha : CAt ⊤ a.fields x)
    {u : Inp ℝ} (hu : u.g ∈ Timed) :
    CAt 1 (uncurry (touchValue a)) (x, u) := by
  have d : CAt ⊤ (a.frozen.input 0) x :=
    Frozen.input_cAt (CAt.const _) (Frozen.data_cAt
      (ha.lower le_top).snd.fst ha.snd.snd.fst ha.snd.snd.snd)
  have hu' : CAt 1 (fderiv ℝ Inp.localF) u :=
    (Inp.localF_cAt (Inp.good_of_temporal hu)).fderiv_right (by norm_cast)
  have h : CAt 1 (fun z => a.acc z.1 + fderiv ℝ Inp.localF z.2 (a.frozen.input 0 z.1)) (x, u) :=
    ((ha.lower le_top).fst.comp _ contDiffAt_fst).add
      ((hu'.chain contDiffAt_snd).clm_apply ((d.lower le_top).chain contDiffAt_fst))
  apply h.congr
  filter_upwards [continuousAt_snd.eventually
    ((Inp.smooth_g u).continuousAt (timed_open.mem_nhds hu))] with z hz
  rw [Inp.fderiv_localF (Inp.good_of_temporal hz)]
  rfl

lemma level3 : 3 ≤ (floorLevel c : ℕ∞) := by
  budget c [] [floorLevel]

namespace Studio

variable {q : ℝ → Play c} (h : Studio j q)
include h

lemma feet_c {x : Pt} (hx : x ∈ j.D.wedge) :
    CAt 1 (fun z => feet (q z.1) ((q z.1).phi z.2)) (0, x) := by
  have dom : (q 0).D = j.D.wedge := by rw [h.stage]; rfl
  have b := h.booth
  have v : (q 0).Valid := by rw [h.stage]; exact b.base.valid
  have i := Play.input_joint (x := (q 0).phi x) (f := fun y => (q y).g)
    v b.settings b.charts
    (by rintro _ ⟨z, hz, rfl⟩; exact (h.field z (dom ▸ hz)).lower level3)
    (by rintro _ ⟨z, hz, rfl⟩; exact h.timed z (dom ▸ hz))
    ⟨x, dom.symm ▸ hx, rfl⟩
  simp only [feet, Play.frozen, h.stage] at i ⊢
  exact CAt.chain (x := ((0 : ℝ), x)) (f := fun z => (z.1, (q z.1).phi z.2))
    i (contDiffAt_fst.prodMk (h.map x))

lemma acc_c {x : Pt} (hx : x ∈ j.D.wedge) :
    CAt 1 (fun z => Graft.acc (q z.1) z.2) (0, x) :=
  CAt.chain (x := ((0 : ℝ), x)) (f := fun z => feet (q z.1) ((q z.1).phi z.2))
    ((Inp.localF_cAt (Inp.good_of_temporal (j := feet (q 0) ((q 0).phi x)) (h.timed x hx))).lower le_top)
    (h.feet_c hx)

variable {a : Target} (ha : COn ⊤ a.fields univ)
include ha

lemma force_c {x : Pt} (hx : x ∈ j.D.wedge) :
    CAt 1 (fun z => a.force (q z.1) ((q z.1).phi z.2)) (0, x) :=
  CAt.chain (x := ((0 : ℝ), x))
    (f := fun z => ((q z.1).phi z.2, feet (q z.1) ((q z.1).phi z.2)))
    (touch_c (u := feet (q 0) ((q 0).phi x)) (ha _ trivial) (h.timed x hx))
    ((h.map x).prodMk (h.feet_c hx))

lemma residual_c {x : Pt} (hx : x ∈ j.D.wedge) (w : ℝ) :
    CAt 1 (uncurry (residual a w q)) (0, x) :=
  (h.acc_c hx).sub ((contDiffAt_fst.mul (CAt.const w⁻¹)).smul (h.force_c ha hx))

lemma wave {x : Pt} (hx : x ∈ j.D.wedge) (w : ℝ) :
    HasDerivAt (fun y => Graft.acc (q y) x)
      (w⁻¹ • a.force (q 0) ((q 0).phi x) + dot (residual a w q) x) 0 := by
  have u := ((hasDerivAt_id' (0 : ℝ)).mul_const w⁻¹).smul (h.force_c ha hx).left.diff1.hasDerivAt
  simp only [zero_mul, zero_smul, zero_add, one_mul] at u
  refine (u.add (hasDot (h.residual_c ha hx w))).congr_of_eventuallyEq ?_
  filter_upwards with y
  exact (add_sub_cancel _ _).symm

end Studio

/-! ### Replay

If the aligned metrics agree on the arena, the waves agree through
the wedge wherever both metrics are sufficiently regular. The
comparison allows translation by a period, or just a past interval.
-/

variable {I : Set ℝ}

section

variable {x : Pt} {p q : Play c} {i : ℤ}

omit [c.Ready]

/-- Slots agree up to translation by `i` periods (over `I`). -/
structure Chime (j : Job c) (I : Set ℝ) (i : ℤ) (p q : Play c) : Prop where
  window : IsOpen I
  slots : ∀ t ∈ I, q.slots (t + i * j.root.L) = p.slots t

namespace Chime

variable (h : Chime j I i p q)
include h

lemma span (hx : x 0 ∈ I) : ∀ᶠ y : Pt in 𝓝 x, y 0 ∈ I :=
  (time_cat x).continuousAt (h.window.mem_nhds hx)

lemma map_eq (hx : x 0 ∈ I) (b : Bool) :
    path b q.slots (j.echo i x) = j.echo i (path b p.slots x) := by
  rw [path, path, j.echo_time, h.slots _ hx, move_echo]

lemma phi (hx : x 0 ∈ I) :
    q.phi (j.echo i x) = j.echo i (p.phi x) := h.map_eq hx true

lemma jac_eq (hx : x 0 ∈ I) (b : Bool) :
    jac (path b q.slots) (j.echo i x) = jac (path b p.slots) x := by
  let ψ := j.echo (-i) ∘ path b q.slots ∘ j.echo i
  rw [← Sample.jac_echo (φ := ψ) (fun _ => j.echo_echo_neg _ _)]
  apply jac_congr
  filter_upwards [h.span hx] with y hy
  simp only [ψ, Function.comp_apply, h.map_eq hy, j.echo_neg_echo]

lemma cusp (hx : x 0 ∈ I) (hp : p.toStage = j.base.toStage) (hq : q.toStage = j.base.toStage)
    (hr : q.rates = p.rates) (hf : q.profile = p.profile)
    (he : q.G (j.echo i (X.cons (x 0) focus)) = p.G (X.cons (x 0) focus)) :
    q.cusp (j.echo i x) = p.cusp x := by
  have step : X.cons (j.echo i x 0) focus = j.echo i (X.cons (x 0) focus) := by
    rw [← X.cons_tail (j.echo i (X.cons (x 0) focus)), j.echo_tail, j.echo_time, j.echo_time]
    simp
  have axis : q.g (q.ray (j.echo i x 0)) = p.g (p.ray (x 0)) := by
    rw [Play.ray, step]
    exact he
  rw [Play.cusp, Play.cusp, axis, j.echo_tail, j.echo_time, h.slots _ hx, hr, hq, hp, hf]
  exact (show Function.Periodic (fun t =>
    Source.cusp (p.g (p.ray (x 0))) (p.slots (x 0)) p.rates j.base.L
      (fun _ => p.profile) t (X.tail x)) j.root.L from
        fun _ => Source.cusp_period _).int_mul i _

end Chime

theorem Chime.chord {p q : Chord c} (h : Chime j I i (p.play j) (q.play j))
    (hv : ∀ t, ((p.play j).pose t).Valid) (hx : x 0 ∈ I)
    (he : q.metric (j.echo i x) = p.metric x) :
    (q.play j).G (j.echo i x) = (p.play j).G x := by
  have valid : ((q.play j).pose (j.echo i x 0)).Valid := by
    rw [Play.pose, j.echo_time, h.slots _ hx]
    exact hv _
  have hy : (p.play j).phi x 0 ∈ I := by simpa
  have jac' : jac (q.play j).psi ((q.play j).phi (j.echo i x)) =
      jac (p.play j).psi ((p.play j).phi x) := by
    rw [h.phi hx]
    exact h.jac_eq hy false
  rw [playG valid, playG (hv _), he, toAL, toAL]
  unfold Play.psi Play.phi at jac'
  rw [jac']

theorem Chime.cuspAT {p q : Chord c} (h : Chime j I i (p.play j) (q.play j))
    (hv : ∀ t, ((p.play j).pose t).Valid)
    (hf : q.profile = p.profile)
    (he : ∀ x : Pt, x 0 ∈ I → q.metric (j.echo i x) = p.metric x)
    (hx : x 0 ∈ I) : q.cusp j (j.echo i x) = p.cusp j x := by
  have ht : X.cons (x 0) focus 0 ∈ I := by simpa
  have ej : jac (q.play j).phi (j.echo i x) = jac (p.play j).phi x := h.jac_eq hx true
  simp only [Chord.cusp, ej, h.cusp hx rfl rfl rfl hf (h.chord hv ht (he _ ht))]

end

/-- Slots, rates and source agree, as do metrics in AL on the arena.
Used for copies (in the sense of `Graft.Copy`, may change off-wedge)
and time translations (pin or probe), as well as comparisons confined
to negative times (pin). Arena = wedge minus axis. -/
structure Replay (j : Job c) (I : Set ℝ) (i : ℤ) (p q : Play c) : Prop extends
    Chime j I i p q where
  past : IsLowerSet I
  booth : BoothOK j p
  stage : q.toStage = j.base.toStage
  rates : q.rates = p.rates
  profile : q.profile = p.profile
  field : ∀ x ∈ j.arena, x 0 ∈ I → q.G (j.echo i x) = p.G x

namespace Replay

variable {x : Pt} {p q : Play c} {i : ℤ} (h : Replay j I i p q)
include h

omit [c.Ready] in
lemma metric_germ (hx : p.psi x ∈ interior j.arena) (ht : x 0 ∈ I) :
    q.g ∘ j.echo i =ᶠ[𝓝 x] p.g := by
  filter_upwards [(h.booth.charts.psi_reg x).continuousAt
    (mem_interior_iff_mem_nhds.mp hx), h.toChime.span ht] with y hy ht
  have ht : p.psi y 0 ∈ I := by simpa
  simpa only [Play.G, Function.comp_apply, h.toChime.phi ht, h.booth.charts.phi_psi]
    using h.field _ hy ht

lemma dial (ht : x 0 ∈ I) :
    lab (j.base.law.freeze (q.g ∘ j.echo i)) =ᶠ[𝓝 x] lab (j.base.law.freeze p.g) :=
  h.booth.base.echo_static h.past (fun y hy => h.metric_germ (h.booth.listens y hy)) ht

omit [c.Ready] in
lemma lab_jet {l : ℕ∞} (hx : x ∈ j.D.wedge) (ht : x 0 ∈ I)
    (hp : CAt l p.g (p.phi x)) (hq : CAt l q.g (q.phi (j.echo i x))) :
    JEq (p.phi x) l (q.g ∘ j.echo i) p.g := by
  rw [h.toChime.phi ht] at hq
  refine JEq.of_closure ((shift_cAt_iff ..).mpr hq) hp ?_
  -- Density up to boundary and axis gives many interior metric germs.
  have e := (mem_closure_iff_frequently.mp (j.wedge_dense h.booth.base.deck hx)).and_eventually
    (h.toChime.span ht)
  rw [mem_closure_iff_frequently]
  apply (h.booth.charts.phi_reg x).continuousAt.tendsto.frequently
  refine e.mono ?_
  rintro y ⟨hy, ht⟩
  exact mem_interior_iff_mem_nhds.mpr (h.metric_germ (x := p.phi y)
    (by rw [h.booth.charts.psi_phi]; exact hy) (by simpa))

lemma gather (hx : x ∈ j.D.wedge) (ht : x 0 ∈ I)
    (hp : CAt 2 p.g (p.phi x)) (hq : CAt 2 q.g (q.phi (j.echo i x))) :
    q.G (j.echo i x) = p.G x ∧ feet q (q.phi (j.echo i x)) = feet p (p.phi x) := by
  have e := h.lab_jet hx ht hp hq
  simp only [Play.G, Function.comp_apply, h.toChime.phi ht,
    feet, Play.frozen, h.stage, h.booth.stage]
  refine ⟨e.value, ?_⟩
  have link := h.booth.base.settings.periodic.move 0 h.booth.base.valid.pos i
  exact (((link.freeze (.shifted q.g)).input (.shifted q.g))
    (p.phi x) trivial).eq_of_nhds.trans
      (Frozen.input_eq_of_jets e.jets (data_eq (h.dial (by simpa))))

end Replay

namespace Studio

variable {q : ℝ → Play c} (h : Studio j q) {p : Play c} (e : Graft.Copy (q 0) p)
include h e

omit [c.Ready] in
lemma replay : Replay j univ 0 (q 0) p where
  window := isOpen_univ
  slots t _ := by simp [e.slots]
  past := isLowerSet_univ
  booth := h.booth
  stage := e.stage.trans h.booth.stage
  rates := e.rates
  profile := e.profile
  field x hx _ := by
    rw [j.echo_zero]
    exact e.metric (by rw [h.booth.stage]; exact hx.1)

lemma frozen : p.frozen = (q 0).frozen := by
  rw [Play.frozen, Play.frozen, e.stage, h.booth.stage]
  refine lab_ext (funext fun x => ?_)
  have a := ((h.replay e).dial (x := x) trivial).eq_of_nhds
  rwa [show p.g ∘ j.echo 0 = p.g from funext fun _ => congrArg _ (j.echo_zero _)] at a

variable (w : p.Reg univ (6 * c.W) p.path)
include w

omit [c.Ready] in
lemma pair {l : ℕ∞} {x : Pt} (hx : x ∈ j.D.wedge) (hl : l ≤ (6 * c.W : ℕ)) :
    CAt l (q 0).g ((q 0).phi x) ∧ CAt l p.g (p.phi (j.echo 0 x)) := by
  have lo : l ≤ floorLevel c := hl.trans (by unfold floorLevel; gcongr; norm_num)
  have hlab : p.phi x ∈ p.lab univ :=
    ⟨x, ⟨by rw [e.stage, h.booth.stage]; exact hx, trivial⟩, rfl⟩
  rw [j.echo_zero]
  exact ⟨(slice_c (h.field x hx)).lower lo, (w.g _ hlab).lower hl⟩

lemma bring {x : Pt} (hx : x ∈ j.D.wedge) :
    feet p (p.phi x) = feet (q 0) ((q 0).phi x) := by
  obtain ⟨a, b⟩ := h.pair e w (l := 2) hx (by budget c [] [floorLevel])
  simpa only [j.echo_zero] using ((h.replay e).gather hx trivial a b).2

lemma transfer (hr : (q 0).rates = j.root.v) :
    EqOn (Graft.acc p) (Graft.acc (q 0)) j.D.wedge ∧ p.velocity = (q 0).velocity := by
  constructor
  · intro x hx
    simp only [Graft.acc, Function.comp_apply, beam_eq, h.bring e w hx]
  funext t
  have hx : X.cons t focus ∈ j.D.wedge := h.booth.base.valid.ray t
  obtain ⟨a, b⟩ := h.pair e w (l := c.arity) hx (by budget c [] [floorLevel])
  have u := (h.replay e).lab_jet hx trivial a b
  rw [show p.g ∘ j.echo 0 = p.g from funext fun _ => congrArg _ (j.echo_zero _)] at u
  rw [Play.velocity, Play.velocity, e.stage, e.slots, e.rates, hr, h.booth.stage]
  exact (Petal.velocity h.booth.base (g := (q 0).g) (t := t) (s := (q 0).slots t) (h.booth.charts.pose_valid t)
    (h.timed _ hx) u.symm).symm

lemma target {x : Pt} (hx : x ∈ j.D.wedge) (a : Target) :
    a.force p (p.phi x) = a.force (q 0) ((q 0).phi x) := by
  rw [touch_eq, touch_eq, h.bring e w hx]
  have hp : p.phi = (q 0).phi := by unfold Play.phi Play.pose; rw [e.slots]
  rw [hp]

end Studio

/-- Conclusions of a replay along two reparametrizations of the plot. -/
structure Echo (j : Job c) (I : Set ℝ) (i : ℤ) (p q : ℝ → Play c) : Prop where
  slots (t : ℝ) (_ : t ∈ I) :
    ∀ᶠ y in 𝓝 0, (q y).slots (t + i * j.root.L) = (p y).slots t
  cusp (x : Pt) (_ : x 0 ∈ I) :
    ∀ᶠ y in 𝓝 0, (q y).cusp (j.echo i x) = (p y).cusp x
  tail (x : Pt) (_ : x ∈ j.D.wedge) (_ : x 0 ∈ I) :
    ∀ᶠ y in 𝓝 0, (q y).tail (j.echo i x) = (p y).tail x
  acc (x : Pt) (_ : x ∈ j.D.wedge) (_ : x 0 ∈ I) :
    ∀ᶠ y in 𝓝 0, Graft.acc (q y) (j.echo i x) = Graft.acc (p y) x

namespace Studio

variable {q : ℝ → Play c} (h : Studio j q)
include h

lemma recent {x : Pt} (hx : x ∈ j.D.wedge) :
    ∀ᶠ y in 𝓝 (0 : ℝ), CAt 2 (q y).g ((q y).phi x) := by
  have p := (h.map x).left.continuousAt
  have c : Tendsto (fun y => (y, (q y).phi x)) (𝓝 0) (𝓝 (0, (q 0).phi x)) :=
    tendsto_id.prodMk_nhds p
  filter_upwards [c.eventually (h.field x hx).ev_nat] with y hy
  exact (slice_c hy).lower ((by decide : (2 : ℕ∞) ≤ 3).trans level3)

lemma echo {i : ℤ} {f g : ℝ → ℝ} (hf : Tendsto f (𝓝 0) (𝓝 0))
    (hg : Tendsto g (𝓝 0) (𝓝 0))
    (he : ∀ᶠ y in 𝓝 0, Replay j I i (q (f y)) (q (g y))) :
    Echo j I i (fun y => q (f y)) (fun y => q (g y)) := by
  have near (x : Pt) (hx : x ∈ j.D.wedge) (ht : x 0 ∈ I) :
      ∀ᶠ y in 𝓝 0, (q (g y)).G (j.echo i x) = (q (f y)).G x ∧
        Graft.acc (q (g y)) (j.echo i x) = Graft.acc (q (f y)) x := by
    have hx' := (j.D.wedge_echo _ (h.booth.base.deck.nest.echo.int_mul i)).mpr hx
    filter_upwards [he, hf.eventually (h.recent hx), hg.eventually (h.recent hx')] with y r a b
    obtain ⟨u, v⟩ := r.gather hx ht a b
    refine ⟨u, ?_⟩
    simp only [Graft.acc, Function.comp_apply, beam_eq, v]
  have cusp (x : Pt) (ht : x 0 ∈ I) :
      ∀ᶠ y in 𝓝 0, (q (g y)).cusp (j.echo i x) = (q (f y)).cusp x := by
    filter_upwards [he, near _ (h.booth.base.valid.ray (x 0)) (by simpa)] with y r e
    exact r.toChime.cusp ht (h.stage _) r.stage r.rates r.profile e.1
  refine ⟨fun t ht => he.mono fun _ r => r.slots t ht, cusp, ?_,
    fun x hx ht => (near x hx ht).mono fun _ => And.right⟩
  intro x hx ht
  filter_upwards [near x hx ht, cusp x ht] with y e c
  simp only [Play.tail, Pi.sub_apply, e.1, c]

end Studio

/-! ### Replays for the finished plot -/
omit [c.Ready] in
lemma BoothOK.congr {p q : Play c} (h : BoothOK j p)
    (e : q.toStage = j.base.toStage) (hs : q.slots = p.slots) : BoothOK j q := by
  have w : q.pose = p.pose := by unfold Play.pose; rw [hs]
  refine ⟨h.base, e, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [w]; exact h.charts.pose_valid
  · rw [w]; exact h.charts.pose_reg
  · rw [w, e, ← h.stage]; exact h.charts.pose_per
  · unfold Play.psi; rw [w]; exact h.listens

section

variable {w : ℝ} {d : Plan v pin n w} {r : Cut} {i : ℤ} {y z : ℝ}

omit [c.Ready] in
lemma cover_echo (i : ℤ) (s : ℝ) (x : Pt) :
    cover j.D s (j.echo i x) = cover j.D s x := by
  simp only [cover, Drum.rel, j.echo_tail]

/-- A rhythmic comparison for the input and trim. Needed at `(0, 0)`
for periodicity (including periodicity of 'rock' below), then
at `(y, y)` (probes) or `(0, y)` (pins, in past). -/
structure Step (d : Plan v pin n w) (r : Cut) (I : Set ℝ) (i : ℤ) (y z : ℝ) : Prop where
  past : IsLowerSet I
  chime : Chime j I i (d.lab y) (d.lab z)
  booth : BoothOK j (d.q r y)
  profile : (d.b z).profile = (d.b y).profile
  bend : ∀ x : Pt, x 0 ∈ I → (d.bend z).metric (j.echo i x) = (d.bend y).metric x
  bump : ∀ x : Pt, x 0 ∈ I → d.bump z (j.echo i x) = d.bump y x
  raw : ∀ x ∈ j.arena, x 0 ∈ I → d.m.metric z (j.echo i x) = d.m.metric y x

namespace Step

variable (s : Step d r I i y z) {x : Pt}
include s

section
omit [c.Ready]
lemma glue (ht : x 0 ∈ I) :
    d.glue z (j.echo i x) = d.glue y x := by
  rw [Plan.glue, Plan.glue, cover_echo, s.bump x ht]

lemma B (ht : x 0 ∈ I) :
    d.B z (j.echo i x) = d.B y x := by
  simp only [Plan.B, Pi.add_apply, Pi.sub_apply, s.glue ht, s.bump x ht, s.bend x ht]

lemma T (ht : x 0 ∈ I) :
    d.T z (j.echo i x) = d.T y x :=
  Chime.cuspAT (p := d.b y) (q := d.b z) s.chime s.booth.charts.pose_valid s.profile (fun _ => s.B) ht

lemma H (hx : x ∈ j.arena) (ht : x 0 ∈ I) :
    d.H z (j.echo i x) = d.H y x := by
  simp only [Plan.H, Pi.sub_apply, Pi.add_apply, s.glue ht, s.B ht, s.T ht, s.raw x hx ht]

lemma toChime : Chime j I i (d.q r y) (d.q r z) :=
  ⟨s.chime.window, s.chime.slots⟩

end

lemma field (e : Step d r univ i 0 0) (hx : x ∈ j.arena) (ht : x 0 ∈ I) :
    d.field r z (j.echo i x) = d.field r y x := by
  have er : d.rock (j.echo i x) = d.rock x := by
    have a : j.base.pull (j.echo i x) = j.base.pull x :=
      s.booth.base.deck.pull_periodic.int_mul i x
    rw [Plan.rock]
    split
    · rfl
    · simp only [Pi.sub_apply, a, e.B (mem_univ (x 0)), e.T (mem_univ (x 0))]
  simp only [Plan.field, Plan.prune, Pi.add_apply, cut, Pi.sub_apply, er, s.B ht, s.T ht,
    cover_echo, s.H hx ht, e.H hx trivial]

lemma replay (e : Step d r univ i 0 0) :
    Replay j I i (d.q r y) (d.q r z) :=
  ⟨s.toChime, s.past, s.booth, rfl,
    -- Avoid a definitional-equality comparison between threaded plots.
    Eq.trans (b := j.root.v) rfl rfl,
    s.profile, fun _ hx ht =>
      Chime.chord (p := d.frame (d.field r) y) (q := d.frame (d.field r) z)
        s.toChime s.booth.charts.pose_valid ht
        (s.field e hx ht)⟩

end Step

end

namespace Good

variable (g : Good K d)
include g

lemma step (r : ℋ Cut) :
    Ev (∀ i y, (pin = false ∨ y = 0) → Step d r univ i y y) := by
  have quiet : Ev (pin = false → ∀ y, d.bend y = j.chord.under j ∧ d.bump y = 0) :=
    Ev.imp_iff.mpr fun hp => g.settle.silent (g.only (Ev.const_iff.mp hp))
  evt [g.booth r, g.source.periodic, g.settle.periodic, quiet] with b a p u
  intro i y hy
  have e : d.bend y = d.bend 0 ∧ d.bump y = d.bump 0 := by
    rcases hy with hp|rfl
    · exact ⟨(u hp y).1.trans (u hp 0).1.symm, (u hp y).2.trans (u hp 0).2.symm⟩
    · exact ⟨rfl, rfl⟩
  have hs := congrArg Chord.slots e.1
  refine ⟨isLowerSet_univ, ⟨isOpen_univ, fun t _ => ?_⟩, b.congr rfl hs, rfl,
    fun x _ => ?_, fun x _ => ?_, fun x hx _ => a y hy x hx i⟩
  · change (d.bend y).slots (t + i * j.root.L) = (d.bend y).slots t
    rw [e.1]; exact p.1.slots.int_mul i t
  · rw [e.1]; exact p.1.metric.int_mul i x
  · rw [e.2]; exact p.2.int_mul i x

lemma pause (r : ℋ Cut) (hp : pin = true) :
    Ev (∀ᶠ y in 𝓝 (0 : ℝ), Step d r (Iio 0) 0 0 y) := by
  evt [g.booth r, g.source.past hp, g.settle.past hp] with b a w
  filter_upwards [w] with y hy
  refine ⟨isLowerSet_Iio _, ⟨isOpen_Iio, fun t ht => ?_⟩, b, ?_,
    fun x ht => ?_, fun x ht => ?_, fun x hx ht => ?_⟩
  · rw [Int.cast_zero, zero_mul, add_zero]
    exact hy.1 t ht
  · simp only [Plan.b, Plan.frame, Chord.profile, ite_eq_left hp]
  · rw [j.echo_zero]; exact (hy.2 x ht).1
  · rw [j.echo_zero]; exact (hy.2 x ht).2
  · rw [j.echo_zero]; exact a y x hx (le_of_lt ht)

end Good

/-! ### Assembling Graft hypotheses (before normalization) -/

omit [c.Ready] in
lemma residual_zero (q : ℝ → Play c) (a : Target) (w : ℝ) :
    residual a w q 0 = Graft.acc (q 0) := by simp [residual, Graft.acc]

namespace Plan

variable {w : ℝ} (d : Plan v pin n w)

def note : Source.Profile := if pin then 0 else d.impulse
def goal (p : Play c) : TenF := w⁻¹ • d.r.force p
def lag (r : Cut) := dot (residual d.r w (d.q r))

end Plan

omit [c.Ready] in
lemma interior_point (hg : Ground j) (hx : Ev (x ∈ interior j.D.wedge)) :
    Point j x :=
  ⟨hg, hx.mono fun h => ⟨interior_subset h, hg.deck.sound.interior_punct_wedge h⟩⟩

namespace Smart

variable (h : Smart K d r)
include h

lemma acceleration : Graft.Dust j K (Graft.acc (d.q r 0)) where
  cont := by
    evt [h.studio] with a
    exact fun _ hx => (slice_c (a.acc_c hx)).continuousAt.continuousWithinAt
  neg x hx e := by
    simpa only [residual_zero] using (h.fog (interior_point h.ground hx) e).1

lemma error : Graft.Dust j K (d.lag r) where
  cont := by
    evt [h.studio, h.target.smooth] with a b
    exact fun _ hx => (dot_cont (a.residual_c b hx k)).continuousWithinAt
  neg x hx e := (h.fog (interior_point h.ground hx) e).2

lemma profiles : Ev (
    (∀ y : ℝ, (d.q r y).profile = (d.q r 0).profile + y • d.note) ∧
    Source.Valid (d.q r 0).profile ∧ Source.Valid d.note ∧ tsupport d.note ⊆ j.box) := by
  have g := h.toGood
  evt [g.bend_valid, g.fire.valid, g.boxed g.fire] with a b t
  have form (y) : (d.q r y).profile =
      (d.bend 0).profile + (if pin then 1 else y) • d.impulse := rfl
  simp only [form, Plan.note]
  split
  · exact ⟨by simp, (a 0).1.add (b.smul _), .zero, by simp⟩
  · exact ⟨by simp, (a 0).1.add (b.smul _), b, t⟩

lemma exacts : Ev (Graft.Exact j (d.q r) d.note d.goal (d.lag r)) := by
  have vel : Ev (∀ t, ∀ᶠ y in 𝓝 0,
      HasDerivAt (d.q r y).slots ((d.q r y).velocity t) t) := by
    refine Ev.forall_iff.mpr fun t => ?_
    evt [h.ray t] with e
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually e]
      with _ hy using hy.2
  evt [h.studio, h.target.smooth, h.profiles, h.toGood.envelope,
    h.toGood.settle.smooth, vel] with a b p box smooth vel
  refine ⟨a.stage, fun _ => rfl, a.booth.settings, a.booth.charts.pose_valid,
    a.timed, a.field, p.1, ⟨p.2.1, box.2 0⟩, p.2.2, smooth, vel, fun _ e w => a.transfer e w rfl,
    fun u e w x hx => ?_⟩
  rw [Plan.goal, Pi.smul_apply, a.target e w hx]
  exact a.wave b hx k

lemma test : Graft.Test j K (d.q r) d.note d.goal (d.lag r) where
  exact := h.exacts
  pose t := h.toGood.pose t
  slots _ hl t := ((h.toGood.slots_joint t).fatten hl).mask le_top
  cusp _ hl := h.cusp hl
  cusp_uc x hx := by
    obtain ⟨L, hl⟩ := larger K
    exact (h.toGood.cusp_high hl ⟨h.ground, hx⟩).uc.congr (h.true_cusp x)
  msg0 _ hl y := Petal.slice ((h.toGood.profile_joint hl y).mask (m' := once) le_top)
  msg1 _ hl y := by
    cases pin
    · exact h.toGood.impulse_sym hl y
    · exact Sym.zero
  tail0 _ := h.ws_tail
  tail1 _ := h.ws_tilt
  acceleration := h.acceleration
  error := h.error

end Smart

section

omit [c.Ready]

lemma stops {u : ℝ → TenF} {x : Pt} {v : T2}
    (h : ∀ᶠ y in 𝓝 0, u y x = v) : dot u x = 0 :=
  (EventuallyEq.deriv_eq (f := fun _ => v) h).trans (deriv_const _ _)

variable {q : ℝ → Play c} {a : Target} {w : ℝ}

lemma echo_one (x : Pt) :
    x + X.cons j.root.L 0 = j.echo 1 x := by simp [Job.echo]

lemma pin_beat
    (e : Echo j univ 1 (fun _ => q 0) (fun _ => q 0))
    (f : Echo j (Iio 0) 0 (fun _ => q 0) q)
    (ha : ∀ x : Pt, x 0 ≤ 0 → a.fields x = 0) :
    Graft.Pins j q (dot (residual a w q)) where
  slots t := by simpa using (e.slots t trivial).self_of_nhds
  cusp x := by rw [echo_one]; exact (e.cusp x trivial).self_of_nhds
  tail x hx := by rw [echo_one]; exact (e.tail x hx trivial).self_of_nhds
  acceleration x hx := by rw [echo_one]; exact (e.acc x hx trivial).self_of_nhds
  slot_past t ht := by simpa using f.slots t ht
  cusp_past x ht := stops (by simpa only [j.echo_zero] using f.cusp x ht)
  tail_past x hx ht := stops (by simpa only [j.echo_zero] using f.tail x hx ht)
  error_past x hx ht := by
    refine stops (v := Graft.acc (q 0) x) ?_
    filter_upwards [f.acc x hx ht] with y hy
    have h : a.force (q y) ((q y).phi x) = 0 := by
      apply zero_target
      have t : (q y).phi x 0 < 0 := by simpa
      filter_upwards [(time_cat _).continuousAt.eventually (gt_mem_nhds t)] with z tz
      exact ha z tz.le
    rw [← hy, j.echo_zero]
    simp [residual, h, Graft.acc]

lemma probe_beat (e : Echo j univ 1 q q)
    (h : Graft.Copy (q 0) j.base)
    (s : ∀ y, (q y).slots = j.base.slots)
    (ha : a = Target.zero) :
    Graft.Probes j q (dot (residual a w q)) where
  base := h
  slots := s
  cusp x := by
    rw [echo_one]; exact EventuallyEq.deriv_eq (e.cusp x trivial)
  tail x hx := by
    rw [echo_one]; exact EventuallyEq.deriv_eq (e.tail x hx trivial)
  error x hx := by
    have step : residual a w q = fun y => Graft.acc (q y) := by
      funext y z
      have h : a.force (q y) ((q y).phi z) = 0 := zero_target _ (by rw [ha]; exact .rfl)
      simp [residual, h, Graft.acc]
    rw [step, echo_one]
    exact EventuallyEq.deriv_eq (e.acc x hx trivial)

end

namespace Smart

variable (h : Smart K d r)
include h

lemma pins (hp : pin = true) : Ev (Graft.Pins j (d.q r) (d.lag r)) := by
  evt [h.studio, h.toGood.step r, h.toGood.pause r hp, h.target.past]
    with a b f t
  have primal (i : ℤ) := b i 0 (.inr rfl)
  exact pin_beat
    (a.echo tendsto_const_nhds tendsto_const_nhds (.of_forall fun _ =>
      (primal 1).replay (primal 1)))
    (a.echo tendsto_const_nhds tendsto_id (f.mono fun _ hy => hy.replay (primal 0)))
    t

lemma silent_wedge (hp : pin = false) :
    Ev (EqOn (d.field r 0) j.base.pull j.D.wedge) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  evt [hx, h.toGood.silent_prune hp r, h.field_c hx] with hx e c
  have u : JEq x 0 (d.field r 0) j.base.pull :=
    JEq.of_closure ((slice_c c).lower zero_le)
      ((h.ground.deck.pull_mid x hx.1.1).lower zero_le)
      (thick_nhds (j.wedge_dense h.ground.deck hx) (.of_forall fun _ a => e a))
  exact u.value

lemma probes (hp : pin = false) : Ev (Graft.Probes j (d.q r) (d.lag r)) := by
  evt [h.studio, h.toGood.step r, h.silent hp, h.toGood.silent_base hp,
    h.silent_wedge hp] with a b t e f
  have s : ∀ y, (d.q r y).slots = j.base.slots := fun y => (e.2.2 y).1
  refine probe_beat (a.echo tendsto_id tendsto_id (.of_forall fun y =>
    (b 1 y (.inl hp)).replay (b _ _ (.inr rfl)))) ?_ s t
  have u := congrArg Chord.profile e.1
  refine ⟨rfl, rfl, (s 0).symm, u.symm, ?_⟩
  intro x hx
  have posed : (d.q r 0).pose = j.base.pose := by unfold Play.pose; rw [s]
  have play : (d.q r 0).G x = toAL (d.q r 0).pose x (d.field r 0 x) :=
    playG (a.booth.charts.pose_valid _)
  have eq : j.base.pull x = toAT j.base.pose x (j.base.G x) := pullTen_eq _ _ _
  rw [play, f hx, eq, posed, inverseAT ((h.toGood.base.charts.pose_reg _).lower le_top)
    (h.toGood.base.charts.pose_valid _)]

end Smart

/-! ### Normalizing the parameter

We rescale the plot about 0. This also scales the pin goal, so a
successful pin gives precisely the desired forcing. For probes we
normalize to match the derivative requested in `Finish`.
-/

namespace Speed

section

variable {E F ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : ℕ∞}

lemma speed_c {f : ℝ × E → F} {x : E} (h : CAt l f (0, x)) (τ : ℝ) :
    CAt l (fun z => f (τ*z.1, z.2)) (0, x) :=
  CAt.chain (f := fun z : ℝ × E => (τ*z.1, z.2))
    (by simpa) ((contDiffAt_const.mul contDiffAt_fst).prodMk contDiffAt_snd)

variable [Axes E ι] [Fintype ι]

lemma speed_sym {G : Gauge} {f : ℋ (ℝ × E → F)} {x : ℋ E} {τ : ℋ ℝ}
    (h : G.Sym l f (0, x) 1 1 once) (hτ : G.Dom τ 1) :
    G.Sym l (fun z => f (τ*z.1, z.2)) (0, x) 1 1 once := by
  have hs : G.Sym l (fun z : ℝ × E => z.1) (0, x) 1 1 once :=
    (drift_linear (.fst ℝ ℝ E)).sym Dom.zero
  have hs' : G.Sym l (fun z : ℝ × E => τ*z.1) (0, x) 1 1 once := by
    simpa only [one_mul] using (Sym.const hτ).mul hs
  let b : Unit ⊕ ι → Option Unit := Sum.elim some (fun _ => none)
  refine Sym.comp_mask (x := (0, x)) (a := b) (b := b) (p := Mask.limit 1)
    (f := fun z : ℝ × E => (τ*z.1, z.2)) ?_
    ((hs'.drift.prodMk (drift_linear (.snd ℝ ℝ E))).fits_one)
    (Tied.prodMk ?_ Tied.untagged)
  · simpa only [mul_zero]
  rintro (_|i) _ _ he
  · exact (he rfl).elim
  evt []
  filter_upwards with y
  rw [pd_inr _ (by fun_prop)]
  simp

end

lemma speed_dot (u : ℝ → TenF) (τ : ℝ) :
    dot (fun y => u (τ*y)) = τ • dot u :=
  funext fun x => by simpa using! deriv_comp_mul_left τ (fun y => u y x) 0

lemma along (τ : ℝ) : Tendsto (fun y => τ * y) (𝓝 0) (𝓝 0) := by
  simpa using (show ContinuousAt (fun y => τ * y) 0 by fun_prop).tendsto

omit [c.Ready]

section

variable {q : ℝ → Play c} {e : TenF}

lemma pins (h : Graft.Pins j q e) (τ : ℝ) :
    Graft.Pins j (fun y => q (τ*y)) (τ • e) where
  slots := by rw [mul_zero]; exact h.slots
  cusp := by rw [mul_zero]; exact h.cusp
  tail := by rw [mul_zero]; exact h.tail
  acceleration := by rw [mul_zero]; exact h.acceleration
  slot_past t ht := by rw [mul_zero]; exact (along τ).eventually (h.slot_past t ht)
  cusp_past x hx := by
    rw [speed_dot (fun y => (q y).cusp), Pi.smul_apply, h.cusp_past x hx, smul_zero]
  tail_past x hx ht := by
    rw [speed_dot (fun y => (q y).tail), Pi.smul_apply, h.tail_past x hx ht, smul_zero]
  error_past x hx ht := by rw [Pi.smul_apply, h.error_past x hx ht, smul_zero]

lemma probes (h : Graft.Probes j q e) (τ : ℝ) :
    Graft.Probes j (fun y => q (τ*y)) (τ • e) where
  base := by rw [mul_zero]; exact h.base
  slots y := h.slots _
  cusp x := by
    rw [speed_dot (fun y => (q y).cusp), Pi.smul_apply, h.cusp x]; rfl
  tail x hx := by
    rw [speed_dot (fun y => (q y).tail), Pi.smul_apply, h.tail x hx]; rfl
  error x hx := by rw [Pi.smul_apply, h.error x hx]; rfl

lemma exacts {msg : Source.Profile} {W : Play c → TenF}
    (h : Graft.Exact j q msg W e) (τ : ℝ) :
    Graft.Exact j (fun y => q (τ*y)) (τ • msg) (τ • W) (τ • e) where
  stage _ := h.stage _
  rates _ := h.rates _
  settings := by rw [mul_zero]; exact h.settings
  pose := by rw [mul_zero]; exact h.pose
  temporal := by rw [mul_zero]; exact h.temporal
  field _ hx := by rw [mul_zero]; exact speed_c (h.field _ hx) _
  profile y := by rw [mul_zero, h.profile (τ*y), mul_comm τ, mul_smul]
  valid := by rw [mul_zero]; exact h.valid
  message := ⟨h.message.1.smul _, (tsupport_smul_subset_right (fun _ => τ) msg).trans h.message.2⟩
  slots := by rw [mul_zero]; exact h.slots
  velocity t := (along τ).eventually (h.velocity t)
  transfer := by rw [mul_zero]; exact h.transfer
  wave p hp reg x hx := by
    rw [mul_zero] at hp
    have u := h.wave p hp reg x hx
    have v : HasDerivAt (fun y => τ*y) τ 0 := by simpa using (hasDerivAt_id' 0).const_mul τ
    rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ← smul_add]
    rw [← mul_zero τ] at u
    exact u.scomp 0 v

end

lemma dust {τ : ℋ ℝ} {u : ℋ TenF} (h : Graft.Dust j K u)
    (hτ : K.Modt τ) : Graft.Dust j K (τ • u) where
  cont := by
    evt [h.cont] with hc
    exact continuousOn_const.smul hc
  neg x hx a := by
    obtain ⟨b, hb⟩ := hτ
    have eq [Cur] : k^b * k^(a-b) = k^a := by rw [← Real.rpow_add K.pos, add_sub_cancel]
    simpa only [eq] using!
      (Sym.const hb.dom).smul (h.neg x hx (a-b))

lemma test {q : ℋ (ℝ → Play c)} {e : ℋ TenF} {msg : ℋ Source.Profile}
    {W : ℋ (Play c → TenF)} (h : Graft.Test j K q msg W e)
    {τ : ℋ ℝ} (hτ : K.Modt τ) :
    Graft.Test j K (fun y => q (τ*y)) (τ • msg) (τ • W) (τ • e) where
  exact := h.exact.mono fun g => exacts g τ
  pose t := by simpa using h.pose t
  slots _ hl t := speed_sym (h.slots _ hl t) (free hl hτ)
  cusp _ hl x := speed_sym (h.cusp _ hl x) (free hl hτ)
  cusp_uc x hx := fun n hn => (h.cusp_uc x hx n hn).mono fun g => speed_c g τ
  msg0 _ hl y := by simpa using h.msg0 _ hl y
  msg1 _ hl y := by simpa only [one_mul] using! (Sym.const (free hl hτ)).smul (h.msg1 _ hl y)
  tail0 _ hl := by simpa using h.tail0 _ hl
  tail1 _ hl := by
    have e [Cur] := speed_dot (fun y => (q y).tail) τ
    simp only [e]
    exact (h.tail1 _ hl).smul (free hl hτ)
  acceleration := by simpa using h.acceleration
  error := dust h.error hτ

end Speed

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem
