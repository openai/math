module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Spaces
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc

/-!
# Space facts for rendering

* `Solid`: a gauge is valid, complete, controls the underlying topology (pointwise
  convergence here), and is invariant by dyadic shifts.
* `Drop p q`: bounded embedding, typically from a higher level to a lower one.
* `Gate p q`: such an embedding with bound 1, and limits downstairs preserve
  ball bounds upstairs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Cyl
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-!
Optional instance shortcuts for real modules formed using additive groups.
This speeds up some of the files on gauges on tuples of fields (where
the same module structures are elaborated many times). As with
`FastInstances`, use where paths are canonical; check signatures.
For raw fields this can be used alongside `FastInstances`, but is
not intended for use with `FastInstances.Normed`.
-/

namespace ModuleShortcut
attribute [scoped instance 1001] AddCommGroup.toAddCommMonoid

variable (E F : Type*) [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

@[reducible] scoped instance (priority := 1001) moduleReal :
    Module ℝ ℝ := by infer_instance

@[reducible] scoped instance (priority := 1001) moduleFun (ι : Type*) :
    Module ℝ (ι → E) := by infer_instance

@[reducible] scoped instance (priority := 1001) moduleMatrix (ι κ : Type*) :
    Module ℝ (Matrix ι κ E) := by infer_instance

@[reducible] scoped instance (priority := 1001) moduleProd :
    Module ℝ (E × F) := by infer_instance

end ModuleShortcut
open scoped ModuleShortcut

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {p p' : Gauge E} {q q' : Gauge F}
variable {ι : Type*} {l : Filter ι} {x : E} {f : ι → E}

section Solid

variable [Dilate E] [Dilate F] [TopologicalSpace E] [TopologicalSpace F]

structure Solid (p : Gauge E) : Prop where
  valid : p.Valid
  complete : p.Complete
  fine (x : E) : p.around x ≤ 𝓝 x
  scroll (j : ℤ) {x : E} {r : ℝ} : p x r → p (Render.scroll j x) r
  continuous_dilate (a : ℝ) : Continuous (dilate a : E → E)

namespace Solid

variable (hp : Solid p)
include hp

theorem tendsto (h : p.Tendsto f l x) : Tendsto f l (𝓝 x) :=
  h.around.mono_right (hp.fine _)

theorem separated [T2Space E] : p.Separated := by
  intro x hx
  have h : p.Tendsto (fun _ => x) (pure ()) 0 :=
    fun _ h => eventually_pure.mpr (by rw [sub_zero]; exact hp.valid.mono hx h.le)
  exact tendsto_nhds_unique tendsto_const_nhds (hp.tendsto h)

theorem scroll_iff {j : ℤ} {r : ℝ} : p (Render.scroll j x) r ↔ p x r :=
  ⟨fun h => scroll_neg_scroll j x ▸ hp.scroll (-j) h, hp.scroll j⟩

theorem continuous_scroll (j : ℤ) : Continuous (Render.scroll j : E → E) :=
  hp.continuous_dilate _

theorem prod (hq : Solid q) : Solid (p.prod q) where
  valid := hp.valid.prod hq.valid
  complete f hm hc := by
    obtain ⟨x, ⟨r, hr⟩, hx⟩ := hp.complete (fun i => (f i).1)
      (fun i => ⟨_, (hm i).choose_spec.1⟩)
      (fun _ h => (hc _ h).imp fun _ H i hi j hj => (H i hi j hj).1)
    obtain ⟨y, ⟨s, hs⟩, hy⟩ := hq.complete (fun i => (f i).2)
      (fun i => ⟨_, (hm i).choose_spec.2⟩)
      (fun _ h => (hc _ h).imp fun _ H i hi j hj => (H i hi j hj).2)
    exact ⟨(x,y), ⟨max r s, hp.valid.mono hr (le_max_left ..), hq.valid.mono hs (le_max_right ..)⟩,
      hx.prodMk hy⟩
  fine _ := by
    rw [Gauge.around_prod, nhds_prod_eq]
    exact Filter.prod_mono (hp.fine _) (hq.fine _)
  scroll j _ _ h := ⟨hp.scroll j h.1, hq.scroll j h.2⟩
  continuous_dilate a := ((hp.continuous_dilate a).comp continuous_fst).prodMk
    ((hq.continuous_dilate a).comp continuous_snd)

theorem pullOn (s : E → Prop) (hv : (p.pullOn s id).Valid)
    (hs : IsClosed {x | s x}) (h : ∀ j x, s x → s (Render.scroll j x)) :
    Solid (p.pullOn s id) where
  valid := hv
  complete f hm hc := by
    obtain ⟨x, ⟨r, hr⟩, hx⟩ := hp.complete f
      (fun i => ⟨_, (hm i).choose_spec.2⟩)
      (fun _ h => (hc _ h).imp fun _ H i hi j hj => (H i hi j hj).2)
    have hx' : (p.pullOn s id).mem x :=
      ⟨r, hs.mem_of_tendsto (hp.tendsto hx) (.of_forall fun i => (hm i).choose_spec.1), hr⟩
    exact ⟨x, hx', fun _ h => (hx _ h).mono fun i hi =>
      ⟨(hv.sub_mem (hm i) hx').choose_spec.1, hi⟩⟩
  fine x := (tendsto_id'.mp (Gauge.tendsto_around_iff.mpr fun _ h =>
    (hv.around_ball (x := x) h).mono fun _ hi => hi.2)).trans (hp.fine x)
  scroll j _ _ hx := ⟨h j _ hx.1, hp.scroll j hx.2⟩
  continuous_dilate := hp.continuous_dilate

theorem loopsG [T2Space E] (n : ℕ) : Solid (loopsG n p) :=
  hp.pullOn _ (loopsG_valid hp.valid) (isClosed_eq (hp.continuous_scroll _) continuous_id)
    (fun _ _ h => h.scroll _)

theorem cssG [T2Space E] : Solid (cssG p) := by
  refine hp.pullOn _ (cssG_valid hp.valid) ?_ (fun j x h a ha => ?_)
  · simp only [IsCSS, Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (hp.continuous_dilate a) continuous_id
  · rw [Render.scroll, dilate_comm, h a ha]

theorem mixG [T2Space E] [ContinuousConstSMul ℝ E] (hq : Solid p') (δ : ℝ) :
    Solid (mixG δ p p') where
  valid := mixG_valid hp.valid hq.valid
  complete f hm hc := by
    obtain ⟨x, ⟨r, hr⟩, hx⟩ := hp.complete f
      (fun i => ⟨_, (hm i).choose_spec.1⟩)
      (fun _ h => (hc _ h).imp fun _ H i hi j hj => (H i hi j hj).1)
    obtain ⟨y, ⟨s, hs⟩, hy⟩ := hq.complete (fun i => δ • f i)
      (fun i => ⟨_, (hm i).choose_spec.2⟩)
      (fun _ h => (hc _ h).imp fun _ H i hi j hj => by rw [← smul_sub]; exact (H i hi j hj).2)
    obtain rfl := tendsto_nhds_unique (hq.tendsto hy) ((hp.tendsto hx).const_smul δ)
    refine ⟨x, ⟨max r s, hp.valid.mono hr (le_max_left ..), hq.valid.mono hs (le_max_right ..)⟩,
      fun _ h => ?_⟩
    filter_upwards [hx _ h, hy _ h] with i hi hi'
    rw [← smul_sub] at hi'
    exact ⟨hi, hi'⟩
  fine x := (tendsto_id'.mp (Gauge.tendsto_around_iff.mpr fun _ h =>
    ((mixG_valid hp.valid hq.valid (δ := δ)).around_ball (x := x) h).mono
      fun _ hi => hi.1)).trans (hp.fine x)
  scroll j _ _ h := mixG_ball.mpr ⟨hp.scroll j h.1, by rw [← map_smul]; exact hq.scroll j h.2⟩
  continuous_dilate := hp.continuous_dilate

end Solid

end Solid

theorem Solid.capG [TopologicalSpace E] [T2Space E] {p : Gauge (V 4 → E)}
    (hp : Solid p) (α : ℝ) : Solid (capG α p) := by
  refine hp.pullOn _ (capG_valid hp.valid) ?_ (fun _ _ h => h.scroll _)
  simp only [Cap, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply _) continuous_const

structure Drop (p p' : Gauge E) : Prop where
  src : p.Valid
  tgt : p'.Valid
  bound : ∃ C : ℝ, 0 < C ∧ ∀ x r, p x r → p' x (C * r)

namespace Drop

variable (h : Drop p p')
include h

theorem op : (p.op p').mem id := by
  obtain ⟨_, hC, b⟩ := h.bound
  exact ⟨_, hC.le, fun _ _ => b _ _⟩

theorem mem (hx : p.mem x) : p'.mem x :=
  ⟨_, h.op.choose_spec.2 hx.choose_spec⟩

theorem tendsto (hx : p.Tendsto f l x) : p'.Tendsto f l x := by
  obtain ⟨C, hC, b⟩ := h.bound
  exact fun r hr => (hx _ (div_pos hr hC)).mono fun _ hi =>
    mul_div_cancel₀ r hC.ne' ▸ b _ _ hi

theorem around : p.around x ≤ p'.around x :=
  tendsto_id'.mp (h.tendsto (Gauge.tendsto_around_iff.mp tendsto_id)).around

theorem compact {K : Set E} (hK : p.Compact K) : p'.Compact K where
  mem _ hx := h.mem (hK.mem hx)
  limit_id u hu := by
    obtain ⟨x, hx, ht⟩ := hK.limit_id u hu
    exact ⟨x, hx, h.tendsto ht⟩

theorem trans {p'' : Gauge E} (g : Drop p' p'') : Drop p p'' where
  src := h.src
  tgt := g.tgt
  bound := by
    obtain ⟨C, hC, b⟩ := h.bound
    obtain ⟨D, hD, c⟩ := g.bound
    exact ⟨_, mul_pos hD hC, fun x r hx => mul_assoc D C r ▸ c _ _ (b _ _ hx)⟩

theorem prod (g : Drop q q') : Drop (p.prod q) (p'.prod q') where
  src := h.src.prod g.src
  tgt := h.tgt.prod g.tgt
  bound := by
    obtain ⟨C, hC, b⟩ := h.bound
    obtain ⟨D, hD, c⟩ := g.bound
    refine ⟨max C D, lt_max_of_lt_left hC, fun x r hx => ?_⟩
    have hr := h.src.nonneg hx.1
    exact ⟨h.tgt.mono (b _ _ hx.1) (mul_le_mul_of_nonneg_right (le_max_left ..) hr),
      g.tgt.mono (c _ _ hx.2) (mul_le_mul_of_nonneg_right (le_max_right ..) hr)⟩

theorem pullOn {s : E → Prop} (hp : (p.pullOn s id).Valid) (hp' : (p'.pullOn s id).Valid) :
    Drop (p.pullOn s id) (p'.pullOn s id) := by
  obtain ⟨C, hC, b⟩ := h.bound
  exact ⟨hp, hp', C, hC, fun _ _ hx => ⟨hx.1, b _ _ hx.2⟩⟩

theorem loopsG [Dilate E] (n : ℕ) : Drop (loopsG n p) (loopsG n p') :=
  h.pullOn (loopsG_valid h.src) (loopsG_valid h.tgt)

theorem cssG [Dilate E] : Drop (cssG p) (cssG p') :=
  h.pullOn (cssG_valid h.src) (cssG_valid h.tgt)

omit h

theorem capG {p p' : Gauge (V 4 → E)} (h : Drop p p') (α : ℝ) : Drop (capG α p) (capG α p') :=
  h.pullOn (capG_valid h.src) (capG_valid h.tgt)

theorem of_ball (hp : p.Valid) (hp' : p'.Valid) (h : ∀ x r, p x r → p' x r) :
    Drop p p' :=
  ⟨hp, hp', 1, zero_lt_one, fun x r => by rw [one_mul]; exact h x r⟩

theorem refl (hp : p.Valid) : Drop p p := of_ball hp hp (fun _ _ => id)

open Ultra
include h in
theorem gbound {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [GRel R B] {x : Hy E} {r : Hy ℝ}
    (hx : GBound R p x r) : GBound R p' x r := by
  obtain ⟨C, _, b⟩ := h.bound
  obtain ⟨s, hs, hs'⟩ := hx
  exact ⟨C * s, hs.mono (b _ _), GRel.pre (B.of_bound (.const_mul C (.refl _))) hs'⟩

end Drop

structure Gate (p p' : Gauge E) : Prop where
  src : p.Valid
  tgt : p'.Valid
  ball {x : E} {r : ℝ} : p x r → p' x r
  closed {x : E} {r : ℝ} {f : ℕ → E} (h : p'.Tendsto f atTop x)
    (hb : ∀ᶠ n in atTop, p (f n) r) : p x r

namespace Gate

theorem refl (hp : p.Valid) : Gate p p :=
  ⟨hp, hp, id, fun h hb => hp.ball_of_tendsto h hb⟩

variable (h : Gate p p')
include h

theorem drop : Drop p p' := .of_ball h.src h.tgt (fun _ _ => h.ball)

theorem prod (g : Gate q q') : Gate (p.prod q) (p'.prod q') where
  src := h.src.prod g.src
  tgt := h.tgt.prod g.tgt
  ball hx := ⟨h.ball hx.1, g.ball hx.2⟩
  closed ht hb := by
    obtain ⟨ht₁, ht₂⟩ := Gauge.tendsto_prod.mp ht
    exact ⟨h.closed ht₁ (hb.mono fun _ h => h.1), g.closed ht₂ (hb.mono fun _ h => h.2)⟩

theorem pullOn {s : E → Prop} (hp : (p.pullOn s id).Valid) (hp' : (p'.pullOn s id).Valid) :
    Gate (p.pullOn s id) (p'.pullOn s id) where
  src := hp
  tgt := hp'
  ball hx := ⟨hx.1, h.ball hx.2⟩
  closed ht hb :=
    ⟨(hp'.ball_of_tendsto ht (hb.mono fun _ h' => ⟨h'.1, h.ball h'.2⟩)).1,
     h.closed (fun _ he => (ht _ he).mono fun _ h' => h'.2) (hb.mono fun _ h' => h'.2)⟩

theorem mixG {q q' : Gauge E} (g : Gate q q') (δ : ℝ) :
    Gate (mixG δ p q) (mixG δ p' q') where
  src := mixG_valid h.src g.src
  tgt := mixG_valid h.tgt g.tgt
  ball hx := ⟨h.ball hx.1, g.ball hx.2⟩
  closed {x r f} ht hb := by
    have ht₂ : q'.Tendsto (fun i => δ • f i) atTop (δ • x) :=
      fun _ he => (ht _ he).mono fun _ h => by rw [← smul_sub]; exact h.2
    exact ⟨h.closed (fun _ he => (ht _ he).mono fun _ h' => h'.1)
        (hb.mono fun _ h' => h'.1), g.closed ht₂ (hb.mono fun _ h' => h'.2)⟩

omit h in
theorem capG {p p' : Gauge (V 4 → E)} (h : Gate p p') (α : ℝ) : Gate (capG α p) (capG α p') :=
  h.pullOn (capG_valid h.src) (capG_valid h.tgt)

end Gate

/-! ## Spaces -/

variable {c : Mode} {k m l : ℕ}

theorem cdGauge_solid {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : Solid (cdGauge (n := n) (E := E) k) where
  valid := cdGauge_valid _
  complete := Cyc.cdGauge_complete
  fine x := by
    refine tendsto_id'.mp (tendsto_pi_nhds.mpr fun y => Metric.tendsto_nhds.mpr fun ε hε =>
      ((cdGauge_valid k).around_ball (x := x) (half_pos hε)).mono fun _ hz => ?_)
    rw [dist_eq_norm]
    exact (CdBall.eval hz y).trans_lt (half_lt_self hε)
  scroll j _ _ h := CdBall.recenter h j
  continuous_dilate _ := continuous_pi (fun _ => continuous_apply _)

theorem cdGauge_drop {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hm : m ≤ k) :
    Drop (cdGauge (n := n) (E := E) k) (cdGauge m) :=
  .of_ball (cdGauge_valid k) (cdGauge_valid m) (fun _ _ h => CdBall.lower h hm)

theorem Gas.phaseGauge_solid {n : ℕ} (hl : l ≠ 0) : Solid (phaseGauge (n := n) l k) where
  valid := phaseGauge_valid
  complete := phaseGauge_complete hl Cyc.cdGauge_complete
  fine x := by
    refine tendsto_id'.mp (tendsto_pi_nhds.mpr fun y =>
      tendsto_pi_nhds.mpr fun z => Metric.tendsto_nhds.mpr fun ε hε =>
      ((phaseGauge_valid (l := l) (k := k)).around_ball (x := x) (half_pos hε)).mono
        fun _ hz => ?_)
    rw [Real.dist_eq]
    exact (PhaseBall.abs_le (x := y) (p := z) hz).trans_lt (half_lt_self hε)
  scroll j _ _ h := PhaseBall.scroll h j
  continuous_dilate _ := continuous_pi (fun _ => continuous_apply _)

theorem launchC_solid : Solid (launchC c k) := by
  refine (Gas.phaseGauge_solid one_ne_zero).pullOn _ launchC_valid ?_
    (fun _ _ h e => by rw [h e, map_zero])
  rw [Set.ofPred_forall]
  exact isClosed_iInter (fun _ => isClosed_eq continuous_id continuous_const)

theorem seedC_solid : Solid (seedC c k) :=
  cdGauge_solid.prod launchC_solid

theorem dataC_solid : Solid (dataC c k) :=
  seedC_solid.prod ((cdGauge_solid.capG _).prod cdGauge_solid)

theorem ctrlC_solid : Solid (ctrlC c k) :=
  seedC_solid.prod ((cdGauge_solid.capG _).prod cdGauge_solid)

theorem forceC_solid : Solid (forceC c k) :=
  cdGauge_solid.prod (cdGauge_solid.capG _)

theorem launchC_drop (hm : m ≤ k) : Drop (launchC c k) (launchC c m) :=
  .of_ball launchC_valid launchC_valid (fun _ _ h => ⟨h.1, Gas.PhaseBall.of_le h.2 hm⟩)

theorem launchC_drop' (hm : c.gas = true → m ≤ k) : Drop (launchC c k) (launchC c m) := by
  cases h : c.gas with
  | true => exact launchC_drop (hm h)
  | false =>
    exact .of_ball launchC_valid launchC_valid (fun _ _ hx =>
      hx.1 h ▸ launchC_valid.zero_of_nonneg (launchC_valid.nonneg hx))

theorem seedC_drop (hm : m ≤ k) : Drop (seedC c k) (seedC c m) :=
  (cdGauge_drop hm).prod (launchC_drop hm)

theorem dataC_drop (hm : m ≤ k) : Drop (dataC c k) (dataC c m) :=
  (seedC_drop hm).prod (((cdGauge_drop hm).capG _).prod (cdGauge_drop hm))

theorem ctrlC_drop (hm : m ≤ k) : Drop (ctrlC c k) (ctrlC c m) :=
  (seedC_drop hm).prod (((cdGauge_drop hm).capG _).prod (cdGauge_drop hm))

theorem forceC_drop (hm : m ≤ k) : Drop (forceC c k) (forceC c m) :=
  (cdGauge_drop hm).prod ((cdGauge_drop hm).capG _)

/-- A small group of Sobolev inclusions used throughout the solver. -/
class SpaceHAPI : Prop where
  hLoc_solid {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ℝ} (hs : 4 ≤ s) : Solid (hLoc (n := 4) (E := E) s)
  hLoc_gate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s t : ℝ} (hs : 4 ≤ s) (h : s ≤ t) : Gate (hLoc (n := 4) (E := E) t) (hLoc s)
  drop_cd_hLoc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} {s : ℝ} (hs : 4 ≤ s) (hk : s ≤ k) :
      Drop (cdGauge (n := 4) (E := E) k) (hLoc s)
  drop_hLoc_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} {s : ℝ} (hk : (k : ℝ) + 4 ≤ s) :
      Drop (hLoc (n := 4) (E := E) s) (cdGauge k)

export SpaceHAPI (hLoc_solid hLoc_gate drop_cd_hLoc drop_hLoc_cd)

section
variable [SpaceHAPI] {s t : ℝ}

theorem ctrlH_solid (hs : 4 ≤ s) : Solid (ctrlH c l s) := by
  have h1 := hs.trans (le_add_of_nonneg_right zero_le_one)
  exact ((hLoc_solid h1).prod launchC_solid).prod
    (((hLoc_solid hs).capG _).prod (hLoc_solid h1))

theorem forceH_solid (hs : 5 ≤ s) : Solid (forceH c s) :=
  (hLoc_solid (by linarith)).prod ((hLoc_solid (by linarith)).capG _)

theorem ctrlH_gate (hs : 4 ≤ s) (h : s ≤ t) : Gate (ctrlH c l t) (ctrlH c l s) := by
  have h1 := hs.trans (le_add_of_nonneg_right zero_le_one)
  exact ((hLoc_gate h1 (add_le_add_left h _)).prod (.refl launchC_valid)).prod
    (((hLoc_gate hs h).capG _).prod (hLoc_gate h1 (add_le_add_left h _)))

theorem forceH_gate (hs : 5 ≤ s) (h : s ≤ t) : Gate (forceH c t) (forceH c s) :=
  (hLoc_gate (by linarith) h).prod ((hLoc_gate (by linarith) (by linarith)).capG _)

theorem drop_ctrlC_H (hs : 4 ≤ s) (hk : s + 1 ≤ k) (hl : c.gas = true → l ≤ k) :
    Drop (ctrlC c k) (ctrlH c l s) := by
  have h1 := hs.trans (le_add_of_nonneg_right zero_le_one)
  exact ((drop_cd_hLoc h1 hk).prod (launchC_drop' hl)).prod
    (((drop_cd_hLoc hs (by linarith)).capG _).prod (drop_cd_hLoc h1 hk))

theorem drop_ctrlH_C (hs : (k : ℝ) + 4 ≤ s) (hl : c.gas = true → k ≤ l) :
    Drop (ctrlH c l s) (ctrlC c k) := by
  have h1 := hs.trans (le_add_of_nonneg_right zero_le_one)
  exact ((drop_hLoc_cd h1).prod (launchC_drop' hl)).prod
    (((drop_hLoc_cd hs).capG _).prod (drop_hLoc_cd h1))

theorem drop_forceC_H (hs : 5 ≤ s) (hk : s ≤ k) : Drop (forceC c k) (forceH c s) :=
  (drop_cd_hLoc (by linarith) hk).prod ((drop_cd_hLoc (by linarith) (by linarith)).capG _)

theorem drop_forceH_C (hs : (k : ℝ) + 5 ≤ s) : Drop (forceH c s) (forceC c k) :=
  (drop_hLoc_cd (by linarith)).prod ((drop_hLoc_cd (by linarith)).capG _)

end

/-! ## Reading membership -/

theorem mem_prod (hp : p.Valid) (hq : q.Valid) {x : E × F} :
    (p.prod q).mem x ↔ p.mem x.1 ∧ q.mem x.2 :=
  ⟨fun ⟨r, h⟩ => ⟨⟨r, h.1⟩, ⟨r, h.2⟩⟩, fun ⟨⟨r, h⟩, s, g⟩ =>
    ⟨max r s, hp.mono h (le_max_left ..), hq.mono g (le_max_right ..)⟩⟩

theorem mem_restrict {E : Type*} {p : Gauge E} {s : E → Prop} {x : E} :
    (p.pullOn s id).mem x ↔ s x ∧ p.mem x :=
  ⟨fun ⟨r, h⟩ => ⟨h.1, r, h.2⟩, fun ⟨h, r, g⟩ => ⟨r, h, g⟩⟩

theorem mem_capG {E : Type*} [Zero E] {p : Gauge (V 4 → E)} {α : ℝ} {f : V 4 → E} :
    (capG α p).mem f ↔ Cap α f ∧ p.mem f :=
  mem_restrict

theorem mem_loopsG [Dilate E] {n : ℕ} :
    (loopsG n p).mem x ↔ Loops n x ∧ p.mem x :=
  mem_restrict

theorem mem_cssG [Dilate E] :
    (cssG p).mem x ↔ IsCSS x ∧ p.mem x :=
  mem_restrict

theorem mem_launchC {f : Launch} :
    (launchC c k).mem f ↔ (c.gas = false → f = 0) ∧ (Gas.phaseGauge 1 k).mem f :=
  mem_restrict

theorem mem_seedC {x : Seed} :
    (seedC c k).mem x ↔ (cdGauge k).mem x.1 ∧ (launchC c k).mem x.2 :=
  mem_prod (cdGauge_valid _) launchC_valid

theorem mem_dataC {x : Data} :
    (dataC c k).mem x ↔ (seedC c k).mem x.1 ∧
      (capG c.α (cdGauge k)).mem x.2.1 ∧ (cdGauge k).mem x.2.2 := by
  rw [dataC, mem_prod seedC_solid.valid ((capG_valid (cdGauge_valid _)).prod (cdGauge_valid _)),
    mem_prod (capG_valid (cdGauge_valid _)) (cdGauge_valid _)]

theorem mem_ctrlC {x : Ctrl} :
    (ctrlC c k).mem x ↔ (seedC c k).mem x.1 ∧
      (capG c.α (cdGauge k)).mem x.2.1 ∧ (cdGauge k).mem x.2.2 := by
  rw [ctrlC, mem_prod seedC_solid.valid ((capG_valid (cdGauge_valid _)).prod (cdGauge_valid _)),
    mem_prod (capG_valid (cdGauge_valid _)) (cdGauge_valid _)]

theorem mem_forceC {x : Force} :
    (forceC c k).mem x ↔ (cdGauge k).mem x.1 ∧ (capG c.α (cdGauge k)).mem x.2 :=
  mem_prod (cdGauge_valid _) (capG_valid (cdGauge_valid _))

theorem mem_forceH [SpaceHAPI] {x : Force} {s : ℝ} (hs : 5 ≤ s) :
    (forceH c s).mem x ↔ (hLoc s).mem x.1 ∧ (capG c.α (hLoc (s-1))).mem x.2 :=
  mem_prod (hLoc_solid (by linarith)).valid (capG_valid (hLoc_solid (by linarith)).valid)

theorem mem_ctrlH [SpaceHAPI] {x : Ctrl} {s : ℝ} (hs : 4 ≤ s) :
    (ctrlH c l s).mem x ↔
      ((hLoc (s+1)).mem x.1.1 ∧ (launchC c l).mem x.1.2) ∧
      (capG c.α (hLoc s)).mem x.2.1 ∧ (hLoc (s+1)).mem x.2.2 := by
  have h1 := hs.trans (le_add_of_nonneg_right zero_le_one)
  rw [ctrlH, mem_prod ((hLoc_solid h1).valid.prod launchC_valid)
    ((capG_valid (hLoc_solid hs).valid).prod (hLoc_solid h1).valid),
    mem_prod (hLoc_solid h1).valid launchC_valid,
    mem_prod (capG_valid (hLoc_solid hs).valid) (hLoc_solid h1).valid]

theorem mem_mixG (hp : p.Valid) (hp' : p'.Valid) {δ : ℝ} (hδ : δ ≠ 0) :
    (mixG δ p p').mem x ↔ p.mem x ∧ p'.mem x := by
  constructor
  · rintro ⟨r, h⟩
    exact ⟨⟨r, h.1⟩, inv_smul_smul₀ hδ x ▸ hp'.smul_mem δ⁻¹ ⟨_, h.2⟩⟩
  · rintro ⟨⟨r, h⟩, h'⟩
    obtain ⟨s, hs⟩ := hp'.smul_mem δ h'
    exact ⟨max r s, hp.mono h (le_max_left ..), hp'.mono hs (le_max_right ..)⟩

open Ultra

theorem gbound_restrict {E : Hy (Type*)} {p : Family (Gauge E)} {x : Family E}
    {R : Hy ℝ → Hy ℝ → Prop} {s : Family (E → Prop)} {r : Hy ℝ} :
    GBound R (p.pullOn s id) x r ↔ Ev (s x) ∧ GBound R p x r := by
  constructor
  · rintro ⟨t, h, ht⟩
    exact ⟨h.mono (fun h => h.1), t, h.mono (fun h => h.2), ht⟩
  · rintro ⟨hx, t, h, ht⟩
    exact ⟨t, hx.and h, ht⟩

theorem gbound_mixG {E : Hy (Type*)} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
    {p q : Family (Gauge E)} {x : Family E}
    {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [GRel R B] {δ r : Hy ℝ}
    (hp : EvValid p) (hq : EvValid q) :
    GBound R (mixG δ p q) x r ↔ GBound R p x r ∧ GBound R q (δ • x) r :=
  hp.both_iff (p' := q.pull (δ • ·))
    (hq.mono fun h => h.pull (fun _ _ => smul_add ..) (fun _ _ => smul_comm ..))

theorem Solid.gbound_scroll [Dilate E] [TopologicalSpace E] {R : Hy ℝ → Hy ℝ → Prop}
    (hp : Solid p) {x : Hy E} {r : Hy ℝ}
    (hx : GBound R p x r) (j : Hy ℤ) :
    GBound R p (Render.scroll j x) r :=
  hx.map (Ev.of_forall (fun _ => hp.scroll j))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
