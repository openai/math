module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight.ExitAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.CylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.LensCore

/-!
# Final leg of a flight: first arrivals and bounded terminal transport

In both first-arrival analyses (ordinary and reflecting), we need uniform
comparison between the final photon readout and a spatial frequency on
a *fixed* earlier chamber E seam. Cf. Ao.

Use hyper-real paths (Ultra). After crossing a fixed E seam a ray is
confined to a compact set; every point has a standard part. Between
times with nearby base points we have local transport control:
use strong causality to trap the sub-ray,
then velocity control for a small region (Lens API). This suffices:

* Whether the velocity (at any fixed rescaling) has a finite nonzero
  limit is locally constant on the shadows. They are connected (see
  `shadow_connected`). Thus we have such a limit everywhere after
  scaling at one seam time (`Track.propagate`).
* At a null infinity readout endpoint, use a normal-component estimate
  to show that if the limiting pairing vanishes, then the whole
  limiting path is on null infinity. Indeed being tangent there
  propagates (`pair_neg`, `Bend.gauge`).
  This contradicts the starting position on the E seam.
  For timelike readouts nonvanishing is immediate.
* This proves uniform frequency comparison across any safe fixed E
  seam (`fee`). Spatial frequency is a nondegenerate gauge there by
  temporality.
* The argument uses any arriving light ray to listeners tending to such
  a configuration. We set this up for first rays: varying angle on
  the sky (`sky_paid`, under the common hypotheses `Settings`) and individual
  freely falling receivers (`rider_paid`). For the latter we also
  show existence and continuity of arrival times by the usual
  closed causal / open chronological sandwich. First rays satisfy
  a `Door` condition used elsewhere to analyze the earlier transit
  through I and deep E.
* The final section specializes to null infinity.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight.Exit

set_option autoImplicit false

public section

noncomputable section

open Filter Set Topology Ultra

/-! ### Compact shadow principle -/

/-- An internal path, each of whose points has a standard part. Any external
predicate locally constant in the standard-part topology must be constant. -/
lemma shadow_connected {T X : Type*} [TopologicalSpace X] [CompletelyNormalSpace X]
    (I : Hy (Set T)) (f : Hy (T → X)) (P : Hy T → Prop)
    (hcon : Ev (IsPreconnected (f '' I)))
    (hsh : ∀ t : Hy T, Ev (t ∈ I) → ∃ x, Near (𝓝 x) (f t))
    (hloc : ∀ t : Hy T, Ev (t ∈ I) → ∀ x, Near (𝓝 x) (f t) →
      ∀ᶠ y in 𝓝 x, ∀ s : Hy T, Ev (s ∈ I) → Near (𝓝 y) (f s) → (P s ↔ P t))
    {a b : Hy T} (ha : Ev (a ∈ I)) (hb : Ev (b ∈ I)) (pa : P a) : P b := by
  by_contra pb
  let G := {x | ∃ t : Hy T, Ev (t ∈ I) ∧ Near (𝓝 x) (f t) ∧ P t}
  let B := {x | ∃ t : Hy T, Ev (t ∈ I) ∧ Near (𝓝 x) (f t) ∧ ¬P t}
  have sep : SeparatedNhds G B := by
    apply separatedNhds_iff_disjoint.mpr
    apply CompletelyNormalSpace.completely_normal <;> apply disjoint_left.mpr
    · rintro x hg ⟨t, ht, hx, hp⟩
      obtain ⟨y, hy, s, hs, hys, hps⟩ := mem_closure_iff_nhds.mp hg _ (hloc t ht x hx)
      exact hp ((hy s hs hys).mp hps)
    · rintro x ⟨t, ht, hx, hp⟩ hb'
      obtain ⟨y, hy, s, hs, hys, hps⟩ :=
        mem_closure_iff_nhds.mp hb' _ (hloc t ht x hx)
      exact hps ((hy s hs hys).mpr hp)
  obtain ⟨U, V, ho, ho', hu, hv, hd⟩ := sep
  have cover : Ev (∀ t ∈ I, f t ∈ U ∪ V) := by
    apply ev_forall.mpr
    intro t
    apply ev_imp.mpr
    intro ht
    obtain ⟨x, hx⟩ := hsh t ht
    apply hx.tendsto
    apply (ho.union ho').mem_nhds
    by_cases h : P t
    · exact Or.inl (hu ⟨t, ht, hx, h⟩)
    · exact Or.inr (hv ⟨t, ht, hx, h⟩)
  obtain ⟨x, hx⟩ := hsh a ha
  obtain ⟨y, hy⟩ := hsh b hb
  have hua : Ev (f a ∈ U) := hx.tendsto (ho.mem_nhds (hu ⟨a, ha, hx, pa⟩))
  have hvb : Ev (f b ∈ V) := hy.tendsto (ho'.mem_nhds (hv ⟨b, hb, hy, pb⟩))
  apply ev_const.mp
  filter_upwards [hcon, cover, hua, hvb, ha, hb] with i con h ua vb ha' hb'
  obtain ⟨z, -, hzu, hzv⟩ := con U V ho ho' (image_subset_iff.mpr h)
    ⟨_, ⟨a, ha', rfl⟩, ua⟩ ⟨_, ⟨b, hb', rfl⟩, vb⟩
  exact disjoint_left.mp hd hzu hzv

/-! ### Nondegenerate tangent shadows -/

open Tangent

section
variable {m : ℕ} {M : Mfd m}

lemma near_base {v : Hy (Tangent M)} {p : Tangent M} (h : Near (𝓝 p) v) :
    Near (𝓝 p.base) v.base := h.map continuous_base.continuousAt

lemma near_vec {v : Hy (Tangent M)} {p : Tangent M} (h : Near (𝓝 p) v) :
    Near (𝓝 p.vec) (coord M (M.chart p.base) v) := by
  rw [← coord_self p]
  exact ((Tangent.tendsto_iff _ (M.mem _)).mp h).2

@[expose] def Good (v : Hy (Tangent M)) : Prop :=
  ∃ p, Near (𝓝 p) v ∧ p.vec ≠ 0

lemma coord_ne {x : M} {p : Tangent M} (hx : p.base ∈ (M.chart x).source) (hp : p.vec ≠ 0) :
    coord M (M.chart x) p ≠ 0 := by
  intro h
  apply hp
  have he : p = ⟨p.base, 0⟩ := by
    refine (chart M x).injOn hx ?_ ?_
    · exact hx
    rw [chart_apply, chart_apply, h]
    simp only [coord, Matrix.mulVec_zero]
  exact congrArg vec he

lemma normalize {v : Hy (Tangent M)} (hv : Ev (v.vec ≠ 0))
    {x : M} (hx : Near (𝓝 x) v.base) :
    ∃ c : Hy ℝ, Ev (0 < c) ∧ Good (c • v) := by
  have hpos : Ev (0 < ‖coord M (M.chart x) v‖) := by
    have hs : Ev (v.base ∈ (M.chart x).source) :=
      hx.tendsto ((M.chart x).open_source.mem_nhds (M.mem x))
    filter_upwards [hs, hv] with i h h' using norm_pos_iff.mpr (coord_ne h h')
  let c : Hy ℝ := ‖coord M (M.chart x) v‖⁻¹
  have hc : Ev (0 < c) := hpos.mono fun h => inv_pos.mpr h
  have h : Ev (coord M (M.chart x) (c • v) ∈ Metric.sphere 0 1) := by
    filter_upwards [hpos, hc] with i h h'
    rw [mem_sphere_zero_iff_norm, coord_smul, norm_smul, Real.norm_eq_abs, abs_of_pos h']
    exact inv_mul_cancel₀ h.ne'
  obtain ⟨w, hw, hlim⟩ := near_of_isCompact (isCompact_sphere ..) h
  let p : Tangent M := ⟨x, w⟩
  refine ⟨c, hc, p, (Tangent.tendsto_iff _ (M.mem p.base)).mpr ⟨hx, ?_⟩, ?_⟩
  · rw [coord_self p]
    exact hlim
  · exact norm_pos_iff.mp (lt_of_lt_of_eq one_pos (mem_sphere_zero_iff_norm.mp hw).symm)

lemma good_iff {v : Hy (Tangent M)} {c : Hy ℝ} (hc : Ev (0 < c)) (h : Good (c • v)) :
    Good v ↔ ∃ r, 0 < r ∧ Near (𝓝 r) c := by
  obtain ⟨p, hp, hp'⟩ := h
  constructor
  · rintro ⟨q, hq, hq'⟩
    have hb : p.base = q.base := tendsto_nhds_unique (near_base hp) (near_base (v := v) hq)
    have h₁ := (near_vec hp).tendsto.norm
    rw [hb] at h₁
    have h₂ := (near_vec hq).tendsto.norm
    have hqpos := norm_pos_iff.mpr hq'
    refine ⟨_, div_pos (norm_pos_iff.mpr hp') hqpos, (h₁.div h₂ hqpos.ne').congr' ?_⟩
    filter_upwards [hc, h₂.eventually_const_lt hqpos] with i hc' he
    rw [Pi.div_apply, div_eq_iff he.ne', coord_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc']
  · rintro ⟨r, hr, hr'⟩
    refine ⟨r⁻¹ • p, ((hr'.tendsto.inv₀ hr.ne').smul hp.tendsto).congr' ?_,
      smul_ne_zero (inv_ne_zero hr.ne') hp'⟩
    filter_upwards [hc] with i hi using inv_smul_smul₀ hi.ne' v

lemma compact_vec_nhds {p : Tangent M} (hp : p.vec ≠ 0) :
    ∃ Z ∈ 𝓝 p, IsCompact Z ∧ ∀ q ∈ Z, q.vec ≠ 0 := by
  have hn : {q : Tangent M | q.vec ≠ 0} ∈ 𝓝 p := by
    have h := ((Tangent.tendsto_iff _ (M.mem p.base)).mp
      (show Tendsto id (𝓝 p) _ from tendsto_id)).2
    rw [coord_self p] at h
    apply mem_of_superset (mem_map.mp (h (compl_singleton_mem_nhds hp)))
    intro q hq (hq' : q.vec = 0)
    apply hq
    change coord M _ q = 0
    rw [coord, hq', Matrix.mulVec_zero]
  let e := chart M p.base
  have he : p ∈ e.source := M.mem p.base
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source he)) (e.tendsto_symm he hn))
  have hc := e.continuousOn_symm.mono (h.trans inter_subset_left)
  have hZ := e.symm.image_mem_nhds (e.map_source he) (Metric.closedBall_mem_nhds _ hr)
  rw [e.left_inv he] at hZ
  exact ⟨_, hZ, (isCompact_closedBall ..).image_of_continuousOn hc,
    image_subset_iff.mpr (h.trans inter_subset_right)⟩

/-- Compact track with local control on (rescaled) tangent transport. -/
structure Track (K : Set M) (I : Hy (Set ℝ)) (v : Hy (ℝ → Tangent M)) : Prop where
  connected : Ev (IsPreconnected ((base ∘ v) '' I))
  nz : Ev (∀ t ∈ I, (v t).vec ≠ 0)
  shadow : ∀ t : Hy ℝ, Ev (t ∈ I) → ∃ x ∈ K, Near (𝓝 x) (v t).base
  hop : ∀ p : Tangent M, p.base ∈ K → ∀ Z ∈ 𝓝 p, ∃ U ∈ 𝓝 p.base, ∃ J ∈ 𝓝 p,
    Ev (∀ t ∈ I, ∀ s ∈ I, (v t).base ∈ U → (v s).base ∈ U →
      ∀ d : ℝ, 0 < d → d • v t ∈ J → d • v s ∈ Z)

variable {K : Set M} {I : Hy (Set ℝ)} {v : Hy (ℝ → Tangent M)}

lemma Track.mem (T : Track K I v) {t : Hy ℝ} {x : M} (ht : Ev (t ∈ I))
    (hx : Near (𝓝 x) (v t).base) : x ∈ K := by
  obtain ⟨y, hy, h⟩ := T.shadow t ht
  exact tendsto_nhds_unique h hx ▸ hy

lemma Track.localize (T : Track K I v) {t d : Hy ℝ} {p : Tangent M} (ht : Ev (t ∈ I))
    (hd : Ev (0 < d)) (hp : Near (𝓝 p) (d • v t)) {Z} (hZ : Z ∈ 𝓝 p) :
    ∃ U ∈ 𝓝 p.base, Ev (∀ s ∈ I, (v s).base ∈ U → d • v s ∈ Z) := by
  have hx : Near (𝓝 p.base) (v t).base := near_base (v := d • v t) hp
  obtain ⟨U, hU, J, hJ, hop⟩ := T.hop p (T.mem ht hx) Z hZ
  refine ⟨U, hU, ?_⟩
  filter_upwards [hop, ht, hd, hx.ev (p := (· ∈ U)) hU, hp.ev (p := (· ∈ J)) hJ]
    with i hi ht' hd' hu hj using fun s hs hs' => hi t ht' s hs hu hs' d hd' hj

lemma Track.propagate (T : Track K I v) {a b : Hy ℝ}
    (ha : Ev (a ∈ I)) (hb : Ev (b ∈ I)) (h : Good (v a)) : Good (v b) := by
  refine shadow_connected I (base ∘ v) (fun t => Good (v t)) T.connected
    (fun t ht => (T.shadow t ht).imp fun _ hx => hx.2) ?_ ha hb h
  intro t ht x hx
  have hn : Ev ((v t).vec ≠ 0) := by
    filter_upwards [T.nz, ht] with i hi ht' using hi t ht'
  -- Normalize at t; this new scale works uniformly in a neighborhood.
  obtain ⟨d, hd, p, hp, hp'⟩ := normalize hn hx
  have he : p.base = x := tendsto_nhds_unique (near_base hp) hx
  subst x
  obtain ⟨Z, hZ, hZc, hZn⟩ := compact_vec_nhds hp'
  obtain ⟨U, hU, hloc⟩ := T.localize ht hd hp hZ
  filter_upwards [eventually_eventually_nhds.mpr hU] with y hy
  intro s hs hys
  have hm : Ev (d • v s ∈ Z) := by
    filter_upwards [hloc, hs, hys.ev hy] with i hi hs' hU' using hi s hs' hU'
  obtain ⟨q, hq, hq'⟩ := near_of_isCompact hZc hm
  exact (good_iff hd ⟨q, hq', hZn q hq⟩).trans (good_iff hd ⟨p, hp, hp'⟩).symm

lemma Track.smul (T : Track K I v) {d : Hy ℝ} (hd : Ev (0 < d)) :
    Track K I (fun t => d • v t) := by
  refine ⟨T.connected, ?_, T.shadow, ?_⟩
  · filter_upwards [hd, T.nz] with i hd' hi
    exact fun t ht => smul_ne_zero hd'.ne' (hi t ht)
  · intro p hp Z hZ
    obtain ⟨U, hU, J, hJ, hop⟩ := T.hop p hp Z hZ
    refine ⟨U, hU, J, hJ, ?_⟩
    filter_upwards [hd, hop] with i hd' hi
    intro t ht s hs htU hsU r hr
    rw [← mul_smul, ← mul_smul]
    exact hi t ht s hs htU hsU _ (mul_pos hr hd')

end

/-! ### Terminal pairing -/

open scoped Matrix

section
variable {N : Mfd 4} {U : Set N} {g : Lor N} {p q : Tangent N}
  {v w : Hy (Tangent N)}

lemma base_eq (hv : Near (𝓝 p) v) (hw : Near (𝓝 q) w) (he : Ev (v.base = w.base)) :
    p.base = q.base := tendsto_nhds_unique_of_eventuallyEq (near_base hv) (near_base hw) he

lemma near_bil (hg : g.GoodOn U) (hp : p.base ∈ U) (hu : Ev (v.base ∈ U))
    (hv : Near (𝓝 p) v) (hw : Near (𝓝 q) w) (he : Ev (v.base = w.base)) :
    Near (𝓝 (bil (g.mat p.base) p.vec q.vec)) (bil (g.mat v.base) v.vec w.vec) := by
  refine (hg.coneLimit hp (near_base hv) hu).tendsto_bil (F := fun i => (@v i).vec)
    (H := fun i => (@w i).vec) hv ?_
  rw [base_eq hv hw he]
  refine hw.tendsto.congr' ?_
  filter_upwards [he] with i hi
  rw [hi]

lemma lim_causal (hg : g.GoodOn U) (hp : p.base ∈ U) (hu : Ev (v.base ∈ U))
    (hv : Near (𝓝 p) v) (hc : Ev (g.causal v.base v.vec)) : g.causal p.base p.vec :=
  (hg.coneLimit hp (near_base hv) hu).causal_of_frequently (F := fun i => (@v i).vec)
    hv (Eventually.frequently hc)

lemma compare_scaled {C d x y : Hy ℝ} (hC : Near atTop C) (hd : Ev (0 < d))
    (hx : ∃ r, 0 < r ∧ Near (𝓝 r) (d * x)) (hy : ∃ r, 0 < r ∧ Near (𝓝 r) (d * y)) :
    Ev (0 < x ∧ C⁻¹ * x ≤ y ∧ y ≤ C * x) := by
  obtain ⟨r, hr, hx⟩ := hx
  obtain ⟨s, hs, hy⟩ := hy
  have hc := (hC.map tendsto_inv_atTop_zero).tendsto
  have h₁ : Ev (C⁻¹ * (d * x) < d * y) :=
    (hc.mul hx.tendsto).eventually_lt hy.tendsto ((zero_mul r).trans_lt hs)
  have h₂ : Ev (C⁻¹ * (d * y) < d * x) :=
    (hc.mul hy.tendsto).eventually_lt hx.tendsto ((zero_mul s).trans_lt hr)
  filter_upwards [hd, hC.ev (eventually_gt_atTop 0), hx.tendsto.eventually_const_lt hr, h₁, h₂]
    with i hd' hC' hx' h₁' h₂'
  rw [mul_left_comm, mul_lt_mul_iff_right₀ hd'] at h₁' h₂'
  exact ⟨pos_of_mul_pos_right hx' hd'.le, h₁'.le, (inv_mul_le_iff₀ hC').mp h₂'.le⟩

end

/-! ### Compactness in the final chamber -/

open Filter Set Topology Ultra World
open scoped Matrix

structure Space (w : Workspace) (B : Set w.N) : Prop extends w.Frame where
  pre : w.Pre B

variable {w : Workspace} {B hz : Set w.N}
  {target : sph 2 → w.N} {sky : sph 2 → Listener w.N} {γ : ℝ → Tangent w.N}
  (H : Space w B) (h : Settings w B hz target sky γ)

local notation "M" => B ∩ w.P
local notation "late" => 𝓝[>] (0 : ℝ)
local notation "emit(" d ")" => Tangent.base (γ (-d))

lemma bank [Lor.LimitAPI] (H : w.Frame) (t : ℝ) :
    ∃ L, IsCompact L ∧ ∀ x ∈ w.E, t ≤ w.t x → ∀ y, w.h.Causal w.W x y → y ∈ L := by
  let K := {x ∈ w.E | w.t x ∈ Icc t 0}
  have hK : IsCompact K := H.ebox.isCompact isCompact_Icc
  have hJ : IsCompact (w.h.future w.Upper (K ∩ w.Upper)) :=
    (H.good.mono (subset_univ _)).isCompact_future_of_no_ray
      H.closed_upper.isLocallyClosed (hK.inter_right H.closed_upper)
      inter_subset_right (fun p hp _ => H.upper_noRay p hp)
  refine ⟨_, hK.union hJ, ?_⟩
  intro x hx ht y hxy
  have memK : ∀ z ∈ w.E, w.h.Causal w.W x z → z ∈ K := fun z hz' hxz =>
    ⟨hz', ht.trans ((H.convex_E.causal hxz hx hz').temporal_le H.temporal_t), H.t_nonpos hz'⟩
  rcases le_total (w.fold y) 0 with hy | hy
  · exact Or.inl (memK y (H.future_E hxy hx hy) hxy)
  · have hyU : y ∈ w.Upper := ⟨hxy.right_mem, hy⟩
    obtain ⟨z, ⟨he, hu⟩, hxz, hzy⟩ := H.split_fold subset_rfl hxy hx hyU
    exact Or.inr ⟨z, ⟨memK z he hxz, hu⟩, H.convex_upper.causal hzy hu hyU⟩

include h in
lemma no_early {K : Set w.N} (hK : IsCompact K) (hKB : K ⊆ B) :
    ∀ᶠ d in late, ∀ y ∈ K, ¬w.h.Causal B emit(d) y := by
  obtain ⟨x, hx⟩ := h.ahead
  have hxB := hx.exists.choose_spec.left_mem
  have hJ := h.gh.diamond isCompact_singleton (singleton_subset_iff.mpr hxB) hK hKB
  filter_upwards [h.escape _ hJ (inter_subset_left.trans
    (Lor.future_subset.trans subset_union_right)), hx] with d hd hx'
  exact fun y hy he => hd ⟨⟨_, rfl, hx'⟩, y, hy, he⟩

include H h in
lemma fades {f : ℝ → w.N} {y} (hy : Tendsto f late (𝓝 y))
    (hc : ∀ᶠ d in late, w.h.Causal B emit(d) (f d)) :
    y ∈ closure B \ B := by
  have hqc := hc.mono fun _ he => subset_closure he.right_mem
  refine ⟨isClosed_closure.mem_of_tendsto hy hqc, ?_⟩
  intro hyB
  have hloc : ∀ᶠ z in 𝓝 y, z ∈ closure B → z ∈ B :=
    eventually_nhdsWithin_iff.mp (nhdsWithin_mono y
      (H.pre.closure_subset.trans H.DW) (H.pre.nhds_W hyB))
  obtain ⟨K, ⟨hk, hK⟩, hKB⟩ := (compact_basis_nhds y).mem_iff.mp hloc
  have hJ := no_early h (hK.inter_right isClosed_closure)
    (fun _ hy => hKB hy.1 hy.2)
  obtain ⟨d, hd, hy', hqc', hc'⟩ := (hJ.and ((hy.eventually_mem hk).and (hqc.and hc))).exists
  exact hd _ ⟨hy', hqc'⟩ hc'

/-! ### Rays as tracks -/

section
variable (w B) in
structure Leg (x y : w.N) (r : ℝ → Tangent w.N) : Prop where
  ray : Ray w.h M x y r
  mem : y ∈ B

variable {x y : w.N} {r : ℝ → Tangent w.N} [LensAPI]

lemma Leg.causal (l : Leg w B x y r) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    w.h.Causal B (r a).base (r b).base := by
  refine (l.ray.causalOn.mono (Icc_subset_Icc ha hb)).causal hab ?_
  intro t ht
  rcases (ht.2.trans hb).lt_or_eq with h' | rfl
  · exact (l.ray.mem t ⟨ha.trans ht.1, h'⟩).1
  · change (r 1).base ∈ B
    exact l.ray.finish.symm ▸ l.mem

lemma Leg.trap (l : Leg w B x y r) {U V : Set w.N}
    (loc : ∀ ⦃p⦄, p ∈ V → ∀ ⦃q⦄, q ∈ V →
      ∀ ⦃z⦄, w.h.Causal B p z → w.h.Causal B z q → z ∈ U)
    {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hav : (r a).base ∈ V) (hbv : (r b).base ∈ V) :
    ∀ t ∈ uIcc a b, (r t).base ∈ U := by
  intro t ht
  rcases mem_uIcc.mp ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact loc hav hbv (l.causal ha.1 h₁ (h₂.trans hb.2)) (l.causal (ha.1.trans h₁) h₂ hb.2)
  · exact loc hbv hav (l.causal hb.1 h₁ (h₂.trans ha.2)) (l.causal (hb.1.trans h₁) h₂ ha.2)
end

include H h in
lemma track [LensAPI] [Lor.LimitAPI] [Lor.PathTheory]
    {d a : Hy ℝ} {r : Hy (ℝ → Tangent w.N)} {y : Hy w.N}
    (hr : Ev (Leg w B emit(d) y r)) (ha : Ev (a ∈ Icc 0 1))
    (m : ℝ) (hm : Ev ((r a).base ∈ w.E ∧ m ≤ w.t (r a).base)) :
    Track w.D (Icc a 1) r := by
  have hBW := H.pre.subset.trans H.DW
  have sub : Ev (Icc a 1 ⊆ Icc 0 1) := ha.mono fun ha' => Icc_subset_Icc ha'.1 le_rfl
  constructor
  · filter_upwards [hr, sub] with i l hsub
    exact isPreconnected_Icc.image _ (l.ray.causalOn.continuousOn.mono hsub)
  · filter_upwards [hr, sub] with i l hsub using fun t ht => l.ray.nz t (hsub ht)
  · intro t ht
    obtain ⟨K, hK, hb⟩ := bank H.toFrame m
    have hmem : Ev ((r t).base ∈ K ∩ closure B) := by
      filter_upwards [hr, ha, hm, ht] with i l ha' hm' ht'
      have hc := l.causal ha'.1 ht'.1 ht'.2
      exact ⟨hb _ hm'.1 hm'.2 _ (hc.mono hBW), subset_closure hc.right_mem⟩
    obtain ⟨y, hy, h⟩ := near_of_isCompact (hK.inter_right isClosed_closure) hmem
    exact ⟨y, H.pre.closure_subset hy.2, h⟩
  · intro p hpD Z hZ
    obtain ⟨J, hJ, U, hU, hop⟩ := h.lens.persists p hpD Z hZ
    obtain ⟨V, hV, loc⟩ := H.strong (H.DW hpD) U hU
    refine ⟨V, hV, J, hJ, ?_⟩
    filter_upwards [hr, sub] with i l hsub
    intro t ht u hu htv huv c _
    have trap := l.trap (fun _ ht _ hu _ htz hzu => loc ht hu (htz.mono hBW) (hzu.mono hBW))
      (hsub ht) (hsub hu) htv huv
    exact hop _ _ _ l.ray t (hsub ht) u (hsub hu) trap c

/-! ### Spatial frequency on an E seam -/

lemma sp_dot {p x : V 4} (hp : p ≠ 0) (hx : 0 < x 0) (hn : x ⬝ᵥ p = 0) : sp p ≠ 0 := by
  intro hs
  have hs' : ∀ i, p (Fin.succ i) = 0 := fun i => congrFun hs i
  simp only [dotProduct, Fin.sum_univ_succ, hs', mul_zero, Finset.sum_const_zero,
    add_zero] at hn
  exact hp (funext (Fin.cases ((mul_eq_zero.mp hn).resolve_left hx.ne') hs'))

lemma ec_chart (H : w.Frame) : IsChart w.N 1 w.ec := H.ebox.chart.of_le (by decide)

lemma weight_pos (H : w.Frame) {p : Tangent w.N} (hpE : p.base ∈ w.E)
    (hc : w.h.IsCausal p) (hn : w.h.normSq p = 0) (hp : p.vec ≠ 0) :
    0 < spWeight w p := by
  have hs := H.ebox.source hpE
  have he := ec_chart H
  let J := jac w.N (flat 4) w.ec p.base
  rw [spWeight, rad_pos_iff]
  apply sp_dot (x := J *ᵥ p.vec)
  · refine mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr ?_)
      (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr
        (H.good.good _ (mem_univ p.base)).det_ne) hp)
    rw [Matrix.det_transpose]
    exact he.det_jac_symm_ne (w.ec.map_source hs)
  · have hJ : jac w.N line w.t p.base = Matrix.replicateRow (Fin 1) (J 0) :=
      (hasJacAt_pi.mp ((he.cdAt hs).hasJacAt le_rfl) 0).jac
    have ht := (H.temporal_t _ hpE).pos _ hc hp
    rw [hJ] at ht
    exact ht
  · unfold J
    rw [dot_transpose_mulVec, Matrix.mulVec_mulVec, he.jac_left_inv hs, Matrix.one_mulVec]
    exact hn

lemma near_flat_fixed {m : ℕ} {x : Hy (V m)} {y : V m} (hx : Near (𝓝 y) x) (v : V m) :
    Near (𝓝 (⟨y, v⟩ : Tangent (flat m))) ⟨x, v⟩ := by
  refine (Tangent.tendsto_iff _ ((flat m).mem y)).mpr ⟨hx, ?_⟩
  rw [coord_self]
  refine tendsto_const_nhds.congr ?_
  intro i
  exact (coord_self (⟨x, v⟩ : Tangent (flat m))).symm

lemma near_weight (H : w.Frame) {p : Tangent w.N} (hpE : p.base ∈ w.E)
    {k : Hy (Tangent w.N)} (hp : Near (𝓝 p) k) :
    Near (𝓝 (spWeight w p)) (spWeight w k) := by
  let J := fun x => jac (flat 4) w.N w.ec.symm (w.ec x)
  let cov := fun k : Tangent w.N => (J k.base)ᵀ *ᵥ (w.h.mat k.base *ᵥ k.vec)
  suffices h : Near (𝓝 (sp (cov p))) (sp (cov k)) from h.map continuous_rad.continuousAt
  refine tendsto_pi_nhds.mpr fun l => ?_
  let i := l.succ
  let e : V 4 := Pi.single i 1
  let q := fun x => (⟨x, J x *ᵥ e⟩ : Tangent w.N)
  have eq : ∀ v : Tangent w.N, cov v i =
      bil (w.h.mat (q v.base).base) (q v.base).vec v.vec := by
    intro v
    have : e ⬝ᵥ cov v = cov v i := (single_dotProduct ..).trans (one_mul _)
    exact this.symm.trans (dot_transpose_mulVec ..)
  have hs := H.ebox.source hpE
  have hs' : Ev (k.base ∈ w.ec.source) :=
    (near_base hp).tendsto (w.ec.open_source.mem_nhds hs)
  have hq : Near (𝓝 (q p.base)) (q k.base) := by
    let F := tangentMap (flat 4) w.N w.ec.symm
    have hm : Near (𝓝 (F ⟨w.ec p.base, e⟩)) (F ⟨w.ec k.base, e⟩) :=
      (near_flat_fixed ((near_base hp).map (w.ec.continuousAt hs)) e).map
        (continuousAt_tangentMap ((ec_chart H).symm_cdAt (w.ec.map_source hs)))
    have he : ∀ x ∈ w.ec.source, F ⟨w.ec x, e⟩ = q x := by
      intro x hx
      change Tangent.mk (w.ec.symm (w.ec x)) (J x *ᵥ e) = _
      rw [w.ec.left_inv hx]
    rw [he _ hs] at hm
    refine hm.tendsto.congr' ?_
    filter_upwards [hs'] with j hj using he _ hj
  change Near (𝓝 (cov p i)) (cov k i)
  rw [eq p]
  exact (near_bil H.good (mem_univ _) (by exact Eventually.of_forall fun _ => mem_univ _)
    hq hp (by exact Eventually.of_forall fun _ => rfl)).tendsto.congr fun _ => (eq _).symm

lemma weight_smul {c : ℝ} (hc : 0 < c) (p : Tangent w.N) :
    spWeight w (c • p) = c * spWeight w p := by
  have hs (x : V 4) : sp (c • x) = c • sp x := rfl
  rw [spWeight, spWeight, smul_base, smul_vec, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hs, rad_smul, abs_of_pos hc]

lemma null_limit (H : w.Frame) {p : Tangent w.N} {c a : Hy ℝ}
    {x y : Hy w.N} {r : Hy (ℝ → Tangent w.N)}
    (hr : Ev (Leg w B x y r)) (ha : Ev (a ∈ Icc 0 1)) (hc : Ev (0 < c))
    (hp : Near (𝓝 p) (c • r a)) :
    w.h.IsCausal p ∧ w.h.normSq p = 0 := by
  have hm : Ev ((c • r a).base ∈ univ) := Eventually.of_forall fun _ => mem_univ _
  refine ⟨lim_causal H.good (mem_univ _) hm hp ?_, ?_⟩
  · filter_upwards [hr, ha, hc] with i l ha' hc'
      using Cone.causal.smul (l.ray.causal a ha') hc'.le
  · refine tendsto_nhds_unique (near_bil H.good (mem_univ _) hm hp hp
      (by exact Eventually.of_forall fun _ => rfl)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hr, ha] with i l ha'
    rw [smul_base, smul_vec, bil_smul_left, bil_smul_right,
      show bil _ _ _ = 0 from l.ray.null _ ha', mul_zero, mul_zero]

/-! ### Uniform final fee -/

variable {T : ℝ} {m : ℕ}

variable (w T m) in
/-- Endpoint is safely later than the fee seam. -/
@[expose] def Clear (x : w.N) : Prop :=
  ∀ᶠ y in 𝓝 x,
    (y ∈ w.W → y ∈ w.E ∨ y ∈ w.Upper) ∧ (y ∈ w.E → -(m * T) < w.t y)

section
variable [Cau.EdgeAPI] [ConnectAPI] [CurvatureAPI]

include H in
lemma pair_neg [Lor.PathTheory] [Lor.LimitAPI] [LensAPI]
    {a c : Hy ℝ} {x y : Hy w.N} {r : Hy (ℝ → Tangent w.N)}
    (hr : Ev (Leg w B x y r)) (ha : Ev (a ∈ Icc 0 1))
    (hE : Ev ((r a).base ∈ w.E)) (hc : Ev (0 < c))
    (tr : Track w.D (Icc a 1) (fun t => c • r t))
    {p q : Tangent w.N} (hp : Near (𝓝 p) (c • r 1)) (hp' : p.vec ≠ 0)
    (e : p.base = q.base) (hq : Across w B q) :
    bil (w.h.mat p.base) p.vec q.vec < 0 := by
  have hpc := (null_limit H.toFrame hr (by exact ev_const.mpr ⟨zero_le_one, le_rfl⟩)
    hc hp).1
  have hg := H.good.good _ (mem_univ p.base)
  rcases hq with ht | ⟨hq, hqbase, F, hF, hnorm⟩
  · exact hg.bil_causal_time hpc (by rw [e]; exact ht) hp'
  refine lt_of_le_of_ne (hg.bil_causal hpc (by rw [e]; exact hq)) ?_
  intro hzero
  let Tang (u : Tangent w.N) := u.base ∉ w.P ∧ u.vec ⬝ᵥ F.dΩ u.base = 0
  let Hit (t : Hy ℝ) := ∃ u, Near (𝓝 u) (c • r t) ∧ Tang u
  have start : Hit 1 := by
    refine ⟨p, hp, e.symm ▸ hqbase.2, ?_⟩
    rw [e, ← hnorm]; rwa [e] at hzero
  have ha₀ : Ev (a ∈ Icc a 1) := ha.mono fun h' => ⟨le_rfl, h'.2⟩
  have ha₁ : Ev (1 ∈ Icc a 1) := ha.mono fun h' => ⟨h'.2, le_rfl⟩
  suffices Hit a by
    obtain ⟨u, hu, hut⟩ := this
    exact hut.1 (H.e_phys ⟨H.ebox.closed.mem_of_tendsto (near_base hu) hE,
      tr.mem ha₀ (near_base hu)⟩)
  refine shadow_connected _ (base ∘ r) Hit tr.connected
    (fun t ht => (tr.shadow t ht).imp fun _ hx => hx.2) ?_ ha₁ ha₀ start
  intro t ht z hz
  obtain ⟨S, hS, f, hf, hop⟩ := Bend.gauge hF (tr.mem ht hz)
  obtain ⟨V, hV, hloc⟩ := H.strong (H.DW (tr.mem ht hz)) S hS
  have sub := H.pre.subset.trans H.DW
  have move (b d : Hy ℝ) (hb : Ev (b ∈ Icc a 1)) (hd : Ev (d ∈ Icc a 1)) {x y}
      (hx : Near (𝓝 x) (r b).base) (hy : Near (𝓝 y) (r d).base)
      (vx : V ∩ S ∈ 𝓝 x) (vy : V ∩ S ∈ 𝓝 y) : Hit b → Hit d := by
    obtain ⟨u, hu, un⟩ := tr.propagate ha₁ hb ⟨p, hp, hp'⟩
    obtain ⟨v, hv, vn⟩ := tr.propagate ha₁ hd ⟨p, hp, hp'⟩
    obtain ⟨cu, iu⟩ := hf u ((tendsto_nhds_unique (near_base hu) hx).symm ▸ (mem_of_mem_nhds vx).2)
      (tr.mem hb (near_base hu)) un
    obtain ⟨cv, iv⟩ := hf v ((tendsto_nhds_unique (near_base hv) hy).symm ▸ (mem_of_mem_nhds vy).2)
      (tr.mem hd (near_base hv)) vn
    rintro ⟨u', hu', tang⟩
    refine ⟨v, hv, iv.mp (le_trans (le_of_tendsto_of_tendsto (hv.map cv)
      ((hu.map cu).tendsto.const_mul 4) ?_) (mul_nonpos_of_nonneg_of_nonpos
        (by norm_num) (iu.mpr (tendsto_nhds_unique hu' hu ▸ tang))))⟩
    filter_upwards [hr, ha, hb, hd, hx.tendsto.eventually_mem vx, hy.tendsto.eventually_mem vy]
      with i l ha' hb' hd' hbv hdv
    have b' := Icc_subset_Icc ha'.1 le_rfl hb'
    have d' := Icc_subset_Icc ha'.1 le_rfl hd'
    exact hop _ _ _ l.ray _ b' _ d'
      (l.trap (fun _ hx _ hy _ h₁ h₂ => hloc hx hy (h₁.mono sub) (h₂.mono sub))
        b' d' hbv.1 hdv.1) c
  have vz := inter_mem hV hS
  filter_upwards [eventually_eventually_nhds.mpr vz] with y vy s hs hy
  exact ⟨move s t hs ht hy hz vy vz, move t s ht hs hz hy vz vy⟩

include H h in
lemma fee [LensAPI] [Lor.LimitAPI] [Lor.PathTheory]
    {d C : Hy ℝ} {r : Hy (ℝ → Tangent w.N)}
    {v : Hy (Tangent w.N)} {q : Tangent w.N}
    (hr : Ev (Leg w B emit(d) v.base r))
    (hC : Near atTop C) (hv : Near (𝓝 q) v)
    (hacross : Across w B q) :
    Ev (Fee w T m C v r) := by
  refine ev_forall.mpr fun a => ev_imp.mpr fun ha' => ev_imp.mpr fun hE =>
    ev_imp.mpr fun ht => ?_
  have ha : Ev (a ∈ Icc 0 1) := ha'.mono fun h' => ⟨h'.1, h'.2.le⟩
  have tr := track H h hr ha _ (hE.and (ht.mono fun h' => h'.ge))
  have ha₀ : Ev (a ∈ Icc a 1) := ha.mono fun h' => ⟨le_rfl, h'.2⟩
  have ha₁ : Ev (1 ∈ Icc a 1) := ha.mono fun h' => ⟨h'.2, le_rfl⟩
  have nz : Ev ((r a).vec ≠ 0) := by
    filter_upwards [tr.nz, ha₀] with i hn haa using hn a haa
  obtain ⟨x, -, hx⟩ := tr.shadow a ha₀
  obtain ⟨c, hc, hp⟩ := normalize nz hx
  refine compare_scaled hC hc ?_ ?_
  · obtain ⟨p, hp, hp'⟩ := hp
    have hpE := H.ebox.closed.mem_of_tendsto (near_base hp) hE
    obtain ⟨hpc, hpn⟩ := null_limit H.toFrame hr ha hc hp
    refine ⟨_, weight_pos H.toFrame hpE hpc hpn hp',
      (near_weight H.toFrame hpE hp).tendsto.congr' ?_⟩
    filter_upwards [hc] with i hc' using weight_smul hc' _
  · obtain ⟨p, hp, hp'⟩ := (tr.smul hc).propagate ha₀ ha₁ hp
    have hf : Ev ((c • r 1).base = v.base) := hr.mono fun l => l.ray.finish
    have hneg := pair_neg H hr ha hE hc (tr.smul hc) hp hp' (base_eq hp hv hf) hacross
    refine ⟨_, neg_pos.mpr hneg, (near_bil H.good (mem_univ _)
      (by exact Eventually.of_forall fun _ => mem_univ _) hp hv hf).tendsto.neg.congr ?_⟩
    intro i
    change -bil _ _ _ = _ * -bil _ _ _
    rw [smul_base, smul_vec, bil_smul_left, mul_neg]

end

include H in
lemma clear {x : w.N} (hx : x ∈ closure B \ B)
    (he : x ∈ w.E → -(m * T) < w.t x) :
    Clear w T m x := by
  have hxW := H.DW (H.pre.closure_subset hx.1)
  have hxpos : 0 < w.ring x := by
    apply lt_of_not_ge
    intro hle
    apply hx.2
    exact (H.past_or_I hxW hle).elim (fun h' => H.pre.past_subset h')
      (fun h' => H.pre.i_subset h')
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ w.W → y ∈ w.E ∨ y ∈ w.Upper := by
    rw [← eventually_nhdsWithin_iff]
    filter_upwards [(H.ring_cut.continuousOn _ hxW).tendsto.eventually_const_lt hxpos,
      self_mem_nhdsWithin] with y hy hyW using H.E_or_upper hyW hy.le
  apply hnear.and
  by_cases hxE : x ∈ w.E
  · have htime := he hxE
    filter_upwards [(H.temporal_t x hxE).cdAt.continuousAt.tendsto.eventually_const_lt htime]
      with y hy _ using hy
  · filter_upwards [H.ebox.closed.isOpen_compl.mem_nhds hxE] with y hy he using (hy he).elim

/-! ### First arrivals -/

section

include H h in
lemma near_chron [Lor.PathCalc] {x y : w.N} (hxy : w.h.Chron w.D x y)
    {ι : Type*} {l : Filter ι} {a b : ι → w.N}
    (hx : Tendsto a l (𝓝 x)) (hy : Tendsto b l (𝓝 y))
    (ha : ∀ᶠ i in l, a i ∈ w.D) (hb : ∀ᶠ i in l, b i ∈ B) :
    ∀ᶠ i in l, w.h.Causal B (a i) (b i) := by
  have ht : Tendsto (fun i => (a i, b i)) l (𝓝[w.D ×ˢ w.D] (x, y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx.prodMk_nhds hy, ha.and (hb.mono fun _ h' =>
      H.pre.subset h')⟩
  filter_upwards [ht.eventually (h.open_chron x y hxy), hb] with i hi hb'
  exact (H.pre.pastSet.mono H.DW).causal
    (hi.causal (H.good.mono (subset_univ _))) hb'

include H h in
lemma earliest [Lor.PathCalc] {L : Listener w.N} {x : w.N} {t : ℝ}
    (ht : IsLeast (L.heard w.h B x) t) (he : Ear M B L t) :
    ¬w.h.Chron w.D x (L.pt t) := by
  intro hc
  obtain ⟨_, _, hv, -⟩ := he.vel
  have hca := near_chron H h hc tendsto_const_nhds hv.continuousAt
    (Eventually.of_forall fun _ => hc.left_mem) he.moves
  have hw : ∀ᶠ u in 𝓝 t, u ∈ L.window := he.window
  obtain ⟨u, hul, huw, hu⟩ := ((frequently_lt_nhds t).and_eventually (hw.and hca)).exists
  exact hul.not_ge (ht.2 ⟨huw, hu⟩)

local notation "event(" L "," d ")" => Listener.event L w.h B emit(d)
variable [Cau.EdgeAPI] [ConnectAPI] [CurvatureAPI]
variable [Lor.PathTheory] [Lor.LimitAPI] [LensAPI]

include H h in
lemma paid {d C : Hy ℝ} (hC : Near atTop C)
    {L : Hy (Listener w.N)} {v : Tangent w.N}
    (ht : Ev (Touch w B γ d L))
    (htarg : Ev (w.h.Causal w.W (event(L,d)).base (L.pt L.stop)))
    (hv : Near (𝓝 v) event(L,d))
    (hclear : Clear w T m v.base) (hacross : Across w B v) :
    Ev (Paid w B T m C γ d L) := by
  have hb : Ev ((event(L,d)).base ∈ B) := ht.mono fun h' => h'.least.1.2.right_mem
  suffices hfl : Ev (∀ r, Ray w.h M emit(d) (event(L,d)).base r →
      Door w B T m (γ (-d)) event(L,d) r ∧ Fee w T m C event(L,d) r) by
    filter_upwards [ht, hfl, htarg] with i htt hh ha using ⟨htt, hh, ha⟩
  refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_
  have leg : Ev (Leg w B emit(d) (event(L,d)).base r) := by
    filter_upwards [hb, hr] with i hb' hr' using ⟨hr', hb'⟩
  refine ev_and.mpr ⟨?_, fee H h leg hC hv hacross⟩
  have sub := H.pre.subset
  filter_upwards [leg, ht, (near_base hv).ev hclear] with i l htt hc
  refine ⟨l.ray, l.mem, ?_, ?_⟩
  · rcases hc.1 (H.DW (sub l.mem)) with hE | hU
    · exact .inr ⟨hE, hc.2 hE⟩
    · exact .inl hU
  · intro t ht' hch
    apply earliest H h htt.least htt.ear
    have he := l.causal ht'.1 ht'.2.le le_rfl
    rw [l.ray.finish] at he
    exact h.push.left (hch.mono sub) (he.mono sub)

omit [Cau.EdgeAPI] [ConnectAPI] [CurvatureAPI] [Lor.PathTheory] [Lor.LimitAPI] [LensAPI] in
/-- Recover uniformity in the two boundary parameters. -/
lemma choose_rate (P : ℝ → ℝ → Prop)
    (h : ∀ d C : Hy ℝ, Near late d → Near atTop C → Ev (P C d)) :
    ∃ C > 0, ∀ᶠ d in late, P C d := by
  have hp : ∀ᶠ p in atTop ×ˢ late, P p.1 p.2 :=
    eventually_iff_near.mpr fun p hp => h p.2 p.1 (hp.map tendsto_snd) (hp.map tendsto_fst)
  exact ((eventually_gt_atTop 0).and hp.curry).exists

include H h in
lemma sky_paid (T : ℝ) (m : ℕ) :
    ∃ C > 0, ∀ᶠ d in late, ∀ θ, Paid w B T m C γ d (sky θ) := by
  refine choose_rate _ fun d C hd hC => ev_forall.mpr fun i => ?_
  have hu : Ev (i ∈ univ) := Eventually.of_forall fun _ => mem_univ _
  obtain ⟨θ, -, hi⟩ := near_of_isCompact isCompact_univ hu
  obtain ⟨v, hv, -, hdir⟩ := h.sky_limit θ
  have lim : Tendsto (fun d => (event(sky θ,d)).base) late (𝓝 v.base) :=
    continuous_base.continuousAt.tendsto.comp (hv.comp (tendsto_id.prodMk tendsto_const_nhds))
  have hx := fades H h lim (h.touch.mono fun _ ht => (ht θ).least.1.2)
  have hp : v.base ∉ w.P :=
    H.regular.isOpen.isClosed_compl.mem_of_tendsto lim
      (h.sky_mem.mono fun _ hm hP => (hm θ).2 ⟨(hm θ).1, hP⟩)
  refine paid H h hC ?_ ?_ (hv.comp (hd.tendsto.prodMk hi.tendsto))
    (clear H hx (fun he => (hp (H.e_phys ⟨he, H.pre.closure_subset hx.1⟩)).elim)) hdir
  · exact (hd.ev h.touch).mono fun h' => h' i
  · filter_upwards [hd.ev h.sky_end] with j hj
    exact (hj i).mono H.DW

end

/-! ### Freely falling receivers -/

section

variable {a : ℝ} {r : ℝ → Tangent w.N} {x : w.N}

variable (w B hz) in
structure Rider (r : ℝ → Tangent w.N) (a : ℝ) : Prop extends Observer w.g M r a where
  end_image : (r 0).base ∈ hz
  end_P : (r 0).base ∈ w.P

local notation "L" => ride r a
local notation "hear" => Listener.heard L w.h B
local notation "atRx" => Listener.first L w.h B

namespace Rider

variable (R : Rider w B hz r a)
include R

lemma end_mem : (0 : ℝ) ∈ Icc a 0 := ⟨R.neg.le, le_rfl⟩

lemma phys : MapsTo (L).pt (Icc a 0) w.P := by
  intro t ht
  rcases ht.2.lt_or_eq with hlt | rfl
  · exact (R.mem _ ⟨ht.1, hlt⟩).2
  · exact R.end_P

lemma cont : ContinuousOn (L).pt (Icc a 0) :=
  fun _ ht => (R.geo.hasVelWithinAt ht).continuousWithinAt

lemma ear {t : ℝ} (ht : t ∈ Ioo a 0) : Ear M B L t := by
  have hi := Ico_mem_nhds ht.1 ht.2
  have htM := R.mem t ⟨ht.1.le, ht.2⟩
  refine ⟨hi, ?_, fun hm => False.elim (hm htM), fun _ _ _ _ huv => huv,
    1, one_pos, ?_, hasDerivAt_id _⟩
  · filter_upwards [hi] with u hu using (R.mem _ hu).1
  · rw [one_smul]
    exact (R.geo.hasVelWithinAt (Ioo_subset_Icc_self ht)).hasVelAt (Icc_mem_nhds ht.1 ht.2)

lemma chron [Lor.GeoAPI] [Lor.PathCalc] (H : w.Frame)
    {t u : ℝ} (ht : a ≤ t) (htu : t < u) (hu : u ≤ 0) :
    w.h.Chron w.D (r t).base (r u).base := by
  rw [← H.same.chron]
  have hp := R.geo.timelikeOn_of H.regular R.phys ordConnected_Icc
    R.end_mem (R.time 0 R.end_mem)
  have sub := Icc_subset_Icc ht hu
  exact (hp.mono sub).chron htu ((R.phys.mono_left sub).mono_right H.PD)

include h in
lemma attain (hx : x ∈ B) (hne : (hear x).Nonempty) : IsLeast (hear x) (atRx x) := by
  have hb : a ∈ lowerBounds (hear x) := fun t ht => ht.1.1
  have hlow : atRx x ∈ lowerBounds (hear x) :=
    fun _ ht => csInf_le ⟨a, hb⟩ ht
  have ht : atRx x ∈ Ico a 0 :=
    ⟨le_csInf hne hb, (hlow hne.some_mem).trans_lt hne.some_mem.1.2⟩
  obtain ⟨s', -, lim, mem⟩ := exists_seq_tendsto_sInf hne ⟨a, hb⟩
  have lim' : Tendsto s' atTop (𝓝[Icc a 0] (atRx x)) := tendsto_nhdsWithin_iff.mpr
    ⟨lim, Eventually.of_forall fun i => Ico_subset_Icc_self (mem i).1⟩
  exact ⟨⟨ht, h.gh.causal_of_tendsto hx (R.mem _ ht).1 tendsto_const_nhds
    ((R.cont _ (Ico_subset_Icc_self ht)).tendsto.comp lim')
    (Eventually.of_forall fun i => (mem i).2)⟩, hlow⟩

variable [Lor.PathCalc]
include H h

lemma late_arrives : ∀ᶠ d in late, IsLeast (hear emit(d)) (atRx emit(d)) := by
  filter_upwards [h.lit _ R.end_image, h.emit] with d hc he
  refine R.attain h he.1.1 ?_
  have hu : Ico a 0 ∈ 𝓝[<] (0 : ℝ) := Ico_mem_nhdsLT R.neg
  have hy : Tendsto (L).pt (𝓝[<] (0 : ℝ)) (𝓝 (r 0).base) :=
    (R.cont 0 R.end_mem).tendsto.mono_left (nhdsWithin_le_of_mem
      (mem_of_superset hu Ico_subset_Icc_self))
  have hm : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ (L).window := hu
  have hca := near_chron H h hc tendsto_const_nhds hy
    (Eventually.of_forall fun _ => hc.left_mem) (hm.mono fun _ ht => (R.mem _ ht).1)
  exact (hm.and hca).exists

lemma limit : Tendsto (fun d => atRx emit(d)) late (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, fun t ht =>
    (R.late_arrives H h).mono fun _ hl => hl.1.1.2.trans ht⟩
  intro t ht
  have hK := isCompact_Icc.image_of_continuousOn
    (R.cont.mono (Icc_subset_Icc (le_refl a) ht.le))
  have hne := no_early h hK (image_subset_iff.mpr fun _ hu =>
    (R.mem _ ⟨hu.1, hu.2.trans_lt ht⟩).1)
  filter_upwards [R.late_arrives H h, hne] with d hl hn
  exact lt_of_not_ge fun hle => hn _ ⟨_, ⟨hl.1.1.1, hle⟩, rfl⟩ hl.1.2

variable [Lor.GeoAPI]

lemma chron_later (hl : IsLeast (hear x) (atRx x)) {t : ℝ}
    (ht : atRx x < t) (ht' : t < 0) : w.h.Chron w.D x (r t).base :=
  h.push.right (hl.1.2.mono H.pre.subset) (R.chron H.toFrame hl.1.1.1 ht ht'.le)

lemma first_cont {l : Filter ℝ} {y : ℝ → w.N} (hy : Tendsto y l (𝓝 x))
    (hl : IsLeast (hear x) (atRx x)) (ha : a < atRx x)
    (he : ∀ᶠ d in l, IsLeast (hear (y d)) (atRx (y d))) :
    Tendsto (fun d => atRx (y d)) l (𝓝 (atRx x)) := by
  have hf := hl.1.1.2
  rw [tendsto_order]
  constructor
  · intro t ht
    obtain ⟨u, hlu, hu⟩ := exists_between (max_lt ha ht)
    have huw : u ∈ Ico a 0 := ⟨(le_max_left ..).trans hlu.le, hu.trans hf⟩
    have hub := (R.mem _ huw).1
    have hn : ¬w.h.Causal B x (r u).base :=
      fun hc => hu.not_ge (hl.2 ⟨huw, hc⟩)
    have nev := (hy.prodMk_nhds tendsto_const_nhds).eventually
      (h.gh.eventually_not_causal hl.1.2.left_mem hub hn)
    filter_upwards [nev, he] with d hnd hld
    apply ((le_max_right ..).trans_lt hlu).trans_le
    by_contra! hearly
    exact hnd ((H.pre.pastSet.mono H.DW).causal
      ((R.chron_later H h hld hearly huw.2).causal (H.good.mono (subset_univ _))) hub)
  · intro t ht
    obtain ⟨u, hu, hut⟩ := exists_between (lt_min ht hf)
    have huw : u ∈ Ico a 0 := ⟨(ha.trans hu).le, hut.trans_le (min_le_right ..)⟩
    have hca := near_chron H h (R.chron_later H h hl hu huw.2) hy tendsto_const_nhds
      (he.mono fun _ hd => H.pre.subset hd.1.2.left_mem)
      (Eventually.of_forall fun _ => (R.mem _ huw).1)
    filter_upwards [hca, he] with d hcd hld using
      (hld.2 ⟨huw, hcd⟩).trans_lt (hut.trans_le (min_le_left ..))

lemma touch : ∀ᶠ d in late, Touch w B γ d L := by
  have hne := h.escape _ (isCompact_Icc.image_of_continuousOn R.cont)
    (image_subset_iff.mpr fun _ ht => Or.inl (R.phys ht))
  filter_upwards [R.late_arrives H h, hne, h.emit, self_mem_nhdsWithin,
    eventually_eventually_nhdsWithin.mpr (R.late_arrives H h),
    (R.limit H h).eventually_const_lt R.neg] with d hl hnd he hd hle ha
  have ht := hl.1.1
  have hear' := R.ear ⟨ha, ht.2⟩
  refine ⟨hl, hear', sub_pos.mpr ht.2, h.null_interior _ he.1 _ (R.mem _ ht)
    (fun eq => hnd ⟨_, Ico_subset_Icc_self ht, eq.symm⟩)
    (hl.1.2.mono H.pre.subset) (earliest H h hl hear'), ?_⟩
  rw [isOpen_Ioi.nhdsWithin_eq hd] at hle
  exact tendsto_const_nhds.sub (R.first_cont H h
    (he.2.continuousAt.tendsto.comp continuous_neg.continuousAt) hl ha hle)

end Rider
end

include H h in
lemma rider_paid [Cau.EdgeAPI] [ConnectAPI] [CurvatureAPI] [Lor.PathTheory] [Lor.LimitAPI]
    [Lor.GeoAPI] [LensAPI] (hT : 0 < T) {r a} (ho : Observer w.g M r a)
    (hi : (r 0).base ∈ hz) (hp : (r 0).base ∈ w.P) :
    Tendsto (fun d => (ride r a).gap w.h B emit(d)) late (𝓝 0) ∧
      ∀ᶠ m in atTop, ∃ C > 0, ∀ᶠ d in late, Paid w B T m C γ d (ride r a) := by
  let R : Rider w B hz r a := ⟨ho, hi, hp⟩
  have hf := R.limit H h
  refine ⟨?_, ?_⟩
  · have hh := (tendsto_const_nhds (x := (0:ℝ))).sub hf
    rw [sub_zero] at hh
    exact hh
  have ha := R.late_arrives H h
  have hv : Tendsto (fun d => (ride r a).event w.h B emit(d)) late (𝓝 (r 0)) :=
    (ho.geo.continuousOn 0 R.end_mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hf, ha.mono fun _ hl => Ico_subset_Icc_self hl.1.1⟩)
  have hx := fades H h (continuous_base.continuousAt.tendsto.comp hv)
    (ha.mono fun _ hl => hl.1.2)
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hT).eventually
    (eventually_gt_atTop (-w.t (r 0).base))] with m hm
  refine choose_rate _ fun d C hd hC =>
    paid H h hC (hd.ev (R.touch H h)) ?_ (hd.map hv) (clear H hx (fun _ => neg_lt.mp hm))
      (.inl ?_)
  · filter_upwards [hd.ev ha] with j hl
    exact ((R.chron H.toFrame hl.1.1.1 hl.1.1.2 le_rfl).causal
      (H.good.mono (subset_univ _))).mono H.DW
  · rw [Lor.Time, ← H.same.time]
    exact ho.time 0 R.end_mem

/-! ### The ordinary sky -/

section
local notation "S" => line ×ᵐ sph 2
variable {F : Sky w.N}

lemma time_vel (p : S) :
    HasVelAt S (fun t => (t, p.2)) (Pi.single 0 1) p.1 := by
  have he : vprod 1 2 (1, 0) = Pi.single 0 1 := by
    ext i
    fin_cases i <;> rfl
  rw [← he]
  exact (hasVelAt_line_iff.mpr (hasDerivAt_id _)).prodMk hasVelAt_const

@[expose] def unitTime (p : S) : Tangent S := ⟨p, Pi.single 0 1⟩

lemma coord_unitTime (x p : S) (hp : p ∈ ((S).chart x).source) :
    coord S ((S).chart x) (unitTime p) = coord S ((S).chart p) (unitTime p) := by
  let k := (vprod 1 2) (0, (sph 2).chart x.2 p.2 - (sph 2).chart p.2 p.2)
  have hc : (S).chart x ∘ (fun t => (t, p.2)) =
      fun t => ((S).chart p ∘ (fun t => (t, p.2))) t + k := by
    funext t
    unfold k
    rw [Function.comp_apply, Function.comp_apply, chart_prod_apply x, chart_prod_apply p,
      ← map_add, Prod.mk_add_mk, add_zero, add_sub_cancel]
  have h := (time_vel p).chart ((S).isChart x) hp
  rw [hc] at h
  exact h.unique (((time_vel p).chart ((S).isChart p) ((S).mem p)).add_const k)

lemma continuous_unitTime : Continuous unitTime := by
  rw [continuous_iff_continuousAt]
  intro p
  refine (Tangent.tendsto_iff p ((S).mem p)).mpr ⟨tendsto_id, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [((S).chart p).open_source.mem_nhds ((S).mem p)] with q hq
  exact (coord_self (unitTime p)).trans
    ((coord_unitTime p q hq).trans (coord_self (unitTime q))).symm

variable {p : ℝ × sph 2}

lemma generator_vel (f : F.Frame w.g w.h w.P w.D) (hp : p ∈ F.dom) :
    HasVelAt w.N (fun u => F.e (u, p.2)) (F.generator p) p.1 := by
  rw [Sky.generator, ← Matrix.mulVec_single_one]
  exact ((f.cd_e p hp).hasJacAt le_rfl).comp_hasVelAt p.1 (time_vel p)

@[expose] def readout (F : Sky w.N) (p : ℝ × sph 2) : Tangent w.N :=
  ⟨F.e p, (F.lapse p)⁻¹ • F.generator p⟩

lemma lapse_cont (f : F.Frame w.g w.h w.P w.D) (hp : p ∈ F.dom) :
    ContinuousAt F.lapse p := by
  let J := tangentMap S line F.bondi ∘ unitTime
  have hc : ContinuousAt J p :=
    (continuousAt_tangentMap (p := unitTime p) (f.cd_bondi p hp)).comp
      continuous_unitTime.continuousAt
  have hvc : ContinuousAt (fun q => (J q).vec) p := by
    have h := ((Tangent.tendsto_iff _ (line.mem (J p).base)).mp hc).2
    rw [coord_self] at h
    exact h.congr fun q => coord_self _
  have eq : ∀ q ∈ F.dom, (J q).vec 0 = F.lapse q := by
    intro q hq
    apply HasDerivAt.unique _ (f.deriv_bondi q hq)
    exact hasVelAt_line_iff.mp (((f.cd_bondi q hq).hasJacAt le_rfl).comp_hasVelAt q.1
      (time_vel q))
  exact ((continuous_apply 0).continuousAt.comp hvc).congr
    (eventually_of_mem (F.isOpen_dom.mem_nhds hp) (fun q hq => eq q hq))

lemma readout_cont (f : F.Frame w.g w.h w.P w.D) (hp : p ∈ F.dom) :
    ContinuousAt (readout F) p := by
  let J := tangentMap S w.N F.e ∘ unitTime
  have hc : ContinuousAt J p :=
    (continuousAt_tangentMap (p := unitTime p) (f.cd_e p hp)).comp
      continuous_unitTime.continuousAt
  have eq : readout F = fun q => (F.lapse q)⁻¹ • J q := by
    funext q
    rw [readout, Sky.generator, ← Matrix.mulVec_single_one]
    rfl
  rw [eq]
  exact ((lapse_cont f hp).inv₀ (f.lapse_pos _ hp).ne').smul hc

lemma ear_flat (hf : F.Pre w.g w.h M B w.P w.D) (end_ : F.End w.g w.h M B w.P w.D)
    {θ : sph 2} {u : ℝ} (hu : u < F.cut B θ) : Ear M B (F.listen B θ) u := by
  have hc := end_.cut_lt θ
  have hface : ∀ᶠ t in 𝓝 u, F.e (t, θ) ∈ B \ M := by
    filter_upwards [gt_mem_nhds hu] with t ht
    have hp : (t, θ) ∈ F.dom := ht.trans hc
    exact ⟨(end_.face t hp θ).mpr ht, fun hm => (hf.ok.e_mem hp).2 hm.2⟩
  have hp : (u, θ) ∈ F.dom := hu.trans hc
  have hl := hf.ok.lapse_pos _ hp
  refine ⟨Iio_mem_nhds hu, hface.mono (fun _ h' => h'.1), fun _ =>
    hface.mono (fun _ h' => h'.2), ?_, _, hl, ?_, hf.ok.deriv_bondi _ hp⟩
  · intro s hs t ht hst
    exact hf.ok.bondi_le hst (lt_trans ht hc) θ
  · change HasVelAt w.N _ (_ • (_⁻¹ • F.generator (u, θ))) u
    rw [smul_inv_smul₀ hl.ne']
    exact generator_vel hf.ok.toFrame hp

lemma neg_limit : Tendsto Neg.neg late (𝓝[<] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [neg_zero] using
      ((continuous_neg.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi 0)).tendsto
  · filter_upwards [self_mem_nhdsWithin] with x hx using neg_neg_of_pos (show 0 < x from hx)

lemma flat_settings [Cau.RoughAPI] [LensAPI] [Lor.PathCalc]
    {wi ma : Bool} {a : ℝ} (H : w.Frame)
    (hf : F.Pre w.g w.h M B w.P w.D)
    (hc : F.End w.g w.h M B w.P w.D)
    (he : w.g.IsEmitter M wi ma a γ) (hs : w.g.Signal M w.σ w.P hz B a γ)
    (ha : F.Arrivals w.g w.h M B a γ) :
    Settings w B hz (fun θ => F.e (F.cut B θ, θ)) (F.listen B) γ := by
  let f (d : ℝ) := F.first w.h B emit(d)
  have hf₀ := hf.ok.toFrame
  have hcut := hc.cut_lt
  have hm := neg_limit.eventually (Ioo_mem_nhdsLT he.neg)
  have hp {d} (hd : -d ∈ Ioo a 0) (θ) : (f d θ, θ) ∈ F.dom :=
    (ha.at_emit _ hd θ).least.1.1.trans (hcut θ)
  have hfc {d} (hd : -d ∈ Ioo a 0) (θ) :
      ContinuousAt (fun p : ℝ × sph 2 => F.first w.h B (γ p.1).base p.2) (-d, θ) :=
    ha.cont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hd, mem_univ _⟩)
  constructor
  · exact hf.lens
  · exact hc.gh
  · exact hf.ok.pushUp (hf.reg.of_le (by decide))
  · intro x y; exact hf.ok.open_chron
  · exact hf.null_interior
  · filter_upwards [hm] with d hd
    exact ⟨he.mem _ hd, (he.geo.hasVelWithinAt hd).hasVelAt (isOpen_Ioo.mem_nhds hd)⟩
  · obtain ⟨b, hb, hb'⟩ := exists_between he.neg
    refine ⟨(γ b).base, ?_⟩
    filter_upwards [neg_limit.eventually (Ioo_mem_nhdsLT hb')] with d hd
    have sub : Icc b (-d) ⊆ Ioo a 0 := Icc_subset_Ioo hb hd.2
    have hca := (he.geo.causalOn he.causal).mono sub
    rw [H.same.causalOn] at hca
    exact hca.causal hd.1.le (fun _ ht => (he.mem _ (sub ht)).1)
  · exact fun K hK hb => neg_limit.eventually (hs.escape K hK hb)
  · intro y hy
    filter_upwards [hm] with d hd
    rw [← H.same.chron]
    exact (hs.reach _ hd _ hy).mono H.PD
  · exact fun θ => rfl
  · filter_upwards [hm] with d hd
    intro θ
    have hl := ha.at_emit _ hd θ
    refine ⟨hl.least, ear_flat hf hc hl.least.1.1, ha.gap_pos _ hd θ, hf.exists_ray hl, ?_⟩
    have hfd : ContinuousAt (fun d => f d θ) d := by
      have he := (hfc hd θ).tendsto.comp
        ((continuous_neg.continuousAt (x := d)).prodMk_nhds (tendsto_const_nhds (x := θ)))
      exact he
    have hc' := (tendsto_const_nhds (x := F.last B θ)).sub
      ((hf₀.cd_bondi _ (hp hd θ)).continuousAt.tendsto.comp
        (hfd.prodMk_nhds (tendsto_const_nhds (x := θ))))
    exact hc'
  · filter_upwards [hm] with d hd
    exact fun θ => ⟨(ha.at_emit _ hd θ).least.1.2.right_mem, fun hi =>
      (hf₀.e_mem (hp hd θ)).2 hi.2⟩
  · filter_upwards [hm] with d hd
    exact fun θ => (hf.ok.causal_face (hp hd θ) (hcut θ)).mpr
      ⟨rfl, (ha.at_emit _ hd θ).least.1.1.le⟩
  · filter_upwards [hm] with d hd
    rw [continuous_iff_continuousAt]
    intro θ
    have hfd : ContinuousAt (f d) θ :=
      (hfc hd θ).comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
    have hc' := (readout_cont hf₀ (hp hd θ)).tendsto.comp (hfd.prodMk_nhds tendsto_id)
    exact hc'
  · intro θ
    have hd : (F.cut B θ, θ) ∈ F.dom := hcut θ
    have hl := hf₀.lapse_pos _ hd
    refine ⟨readout F (F.cut B θ, θ), ?_, rfl,
      .inr ⟨Cone.causal.smul (hf₀.future _ hd) (inv_nonneg_of_nonneg hl.le),
        hf₀.e_mem hd, F, hf, ?_⟩⟩
    · have ht : Tendsto (fun p : ℝ × sph 2 => f p.1 p.2) (late ×ˢ 𝓝 θ)
          (𝓝 (F.cut B θ)) := by
        refine (hc.continuous_cut.continuousAt.tendsto.comp tendsto_snd).congr_dist ?_
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        have hu := neg_limit.eventually (ha.uniform ε hε)
        filter_upwards [tendsto_fst.eventually (hu.and hm)] with p h
        have hf' : f p.1 p.2 < F.cut B p.2 := (ha.at_emit _ h.2 p.2).least.1.1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq,
          Function.comp_apply, abs_of_pos (sub_pos.mpr hf')]
        exact h.1 p.2
      exact (readout_cont hf₀ hd).tendsto.comp (ht.prodMk_nhds tendsto_snd)
    · dsimp only [readout]
      rw [Matrix.mulVec_smul, hf₀.normalization _ hd, inv_smul_smul₀ hl.ne']
  · exact hm.mono fun _ hd => ha.gap_cont _ hd
  · intro θ
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hm, neg_limit.eventually (ha.gap_uniform ε hε)] with d hd hu
    change dist (F.gap w.h B emit(d) θ) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos (ha.gap_pos _ hd θ)]
    exact hu θ

end

theorem makeExitAPI [CylinderAPI] [Lor.PathTheory] [Lor.LimitAPI]
    [Lor.GeoAPI] [LensAPI] [Cau.RoughAPI] [Sky.API] [ConnectAPI]
    [CurvatureAPI] [Cau.EdgeAPI] : ExitAPI where
  settings := flat_settings
  sky H hb h := sky_paid ⟨H, hb⟩ h
  observer H hb h hT ho := rider_paid ⟨H, hb⟩ h hT ho
  flat {w _ _ _ _ _ G F s _ _ _ _} H hg he hs ha := by
    have up : w.D \ w.P ⊆ w.Upper := by
      rintro x ⟨hd, hn⟩
      rcases H.cover (H.DW hd) with hp | hi | he | hu
      · exact (hn (H.past_subset hp)).elim
      · exact (hn (H.i_subset hi)).elim
      · exact (hn (H.e_phys ⟨he, hd⟩)).elim
      · exact hu
    have hf := H.cyl.closed
    have eq : (fun θ => F.e (F.cut (w.preA G s) θ, θ)) =
        (fun θ => s.F (0, 1, s.L (F.e (0, θ)))) := by
      rw [hf.cut_zero]
      exact funext fun _ => (H.strip.F_scri H.sky.toFrame up (abs_zero.trans_lt H.strip.pos)).symm
    rw [Use, ← eq]
    exact flat_settings H.toFrame hf.toPre (hf.paint.end_spec hg) he hs ha

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Obs.Flight.Exit.makeExitAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight.Exit
