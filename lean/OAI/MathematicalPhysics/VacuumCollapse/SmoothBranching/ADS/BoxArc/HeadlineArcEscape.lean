module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineArcAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Escape and barriers

Geometric tools to realize an AF box. Two parts:

* global causality and escape;
* local geometry (rim, barriers, crown).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.BoxArc

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter Coord Quiet
open scoped _root_.ContDiff Real _root_.Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-!
# From cap geometry to the development

The criterion is `Scene` → `Fits`.

* Escape to Scri: at a conformal boundary point admitting a `Trail`
  (roughly: a timelike line entering from inside), one cannot also
  accumulate in a GH isometric extension. Otherwise we can place
  the line (near the point) in a compact diamond. This is impossible
  by the speed estimate in a chart at its endpoint: if the chart
  time converges then the conformal factor times the velocity gets
  arbitrarily small, by mean value.
* The scene: besides local geometry (`Barrier`, `Trail` and the
  collar of negative depth outside the halo turned into an actual
  development here), `Optics` controls the unbounded end.
* Cauchy: consider any line. Optics means that neither direction
  goes to spatial infinity; thus by strong causality on the closed
  region we get endpoints. The lower end can't be at Scri or a top,
  by the barriers; it has to be at negative depth, and similarly
  the upper end at positive depth.
* Coverage: in the quiet case the embedding on the physical part
  of the halo is proper (control preimages by Cauchy shadows,
  monotonicity of radius in the far end and escape as above).
  Thus its image is clopen in the past of the initial surface.
-/

section

section

abbrev phys (c : Cartan.Cap) := Lor.ofSlice c.physical
abbrev conformal (c : Cartan.Cap) := Lor.ofSlice c.g

variable {c : Cartan.Cap} {U : Set (V 4)} {p v : V 4}

private lemma scalar_test {f g : ℝ → ℝ} (hf : Tendsto f (𝓝[<] 0) (𝓝 0))
    (h : ∀ᶠ t in 𝓝[<] 0, HasDerivAt f (g t) t) :
    ∃ s : ℝ → ℝ, Tendsto s (𝓝[<] 0) (𝓝[<] 0) ∧
      Tendsto (fun t => s t * g (s t)) (𝓝[<] 0) (𝓝 0) := by
  obtain ⟨a, ha, he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  have h0 : ∀ᶠ t in 𝓝[<] 0, ∃ s ∈ Ioo t 0, t * g s = f t := by
    filter_upwards [Ioo_mem_nhdsLT ha] with t ht
    simpa using exists_ratio_hasDerivAt_eq_ratio_slope' f g ht.2 id (fun _ => 1)
      (fun _ hs => he ⟨ht.1.trans hs.1, hs.2⟩) (fun _ _ => hasDerivAt_id _)
      ((he ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) nhdsWithin_le_nhds hf
      nhdsWithin_le_nhds
  obtain ⟨s, hs⟩ := h0.choice
  refine ⟨s, tendsto_nhdsWithin_iff.mpr ⟨?_, hs.mono fun _ h => h.1.2⟩, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := id) nhdsWithin_le_nhds
      tendsto_const_nhds (hs.mono fun _ h => h.1.1.le) (hs.mono fun _ h => h.1.2.le)
  refine squeeze_zero_norm' ?_ (by simpa using hf.abs)
  filter_upwards [hs] with t ht
  rw [Real.norm_eq_abs, ← ht.2, abs_mul, abs_mul]
  rw [abs_of_neg ht.1.2, abs_of_neg (ht.1.1.trans ht.1.2)]
  exact mul_le_mul_of_nonneg_right (neg_le_neg ht.1.1.le) (abs_nonneg _)

private lemma speed_test {f : ℝ → ℝ} {w : ℝ → V 4}
    {A : ℝ → Mat 4 4} {u : ℝ → ℝ} {b : ℝ}
    (hf : Tendsto f (𝓝[<] 0) (𝓝 0))
    (h : ∀ᶠ t in 𝓝[<] 0, HasDerivAt f (w t 0) t)
    (ha : Tendsto A (𝓝[<] 0) (𝓝 (eta 4)))
    (hd : DifferentiableAt ℝ u 0) (hz : u 0 = 0)
    (hb : b < 0)
    (hl : Tendsto (fun t => bil (A t) (u t • w t) (u t • w t)) (𝓝[<] 0) (𝓝 b)) :
    False := by
  obtain ⟨s, hs, htt⟩ := scalar_test hf h
  have h0 : Tendsto (fun t => u (s t) * w (s t) 0) (𝓝[<] 0) (𝓝 0) := by
    have hu := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp
      (hs.mono_right (nhdsLT_le_nhdsNE _))
    have := hu.mul htt
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hs.eventually_mem self_mem_nhdsWithin] with t (ht : s t < 0)
    rw [Function.comp_apply, slope_def_field, hz, sub_zero, sub_zero, ← mul_assoc,
      div_mul_cancel₀ _ ht.ne]
  obtain ⟨C, _, he⟩ := (sliced_eta 4).eventually_speed_abs
  have h1 : Tendsto (fun t => u (s t) • w (s t)) (𝓝[<] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [abs_zero, mul_zero] using h0.abs.const_mul C)
    filter_upwards [hs.eventually (ha.eventually he),
      hs.eventually (hl.eventually_lt_const hb)] with t e ht
    exact e _ ht.le
  have := tendsto_nhds_unique (hl.comp hs) ((ha.comp hs).bil h1 h1)
  exact hb.ne (by simpa [bil] using this)

def streak (p v : V 4) (t : ℝ) := p + t • v

@[simp] lemma streak_zero : streak p v 0 = p := by simp [streak]

lemma streak_deriv (t : ℝ) : HasDerivAt (streak p v) v t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add p

lemma streak_limit : Tendsto (streak p v) (𝓝[<] 0) (𝓝 p) := by
  simpa using (streak_deriv (p := p) (v := v) 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio 0))

private lemma no_flat_limit {W : Set (V 4)} {f : V 4 → V 4} {g : Lor (flat 4)}
    (hc : c.Vacuum ∞ p) (hz : c.Ω p = 0) (hv : bil (c.g p) v v < 0)
    (hs : ∀ᶠ t in 𝓝[<] 0, streak p v t ∈ U ∧ 0 < c.Ω (streak p v t))
    (h : (phys c).LocalIso g ∞ U W f)
    (hl : Tendsto (f ∘ streak p v) (𝓝[<] 0) (𝓝 0))
    (hg : Tendsto g.mat (𝓝 0) (𝓝 (eta 4))) : False := by
  have hd : DifferentiableAt ℝ (c.Ω ∘ streak p v) 0 :=
    (by rw [streak_zero]; exact hc.cd_Ω.differentiableAt (by decide) :
      DifferentiableAt ℝ c.Ω (streak p v 0)).comp _ (streak_deriv _).differentiableAt
  refine speed_test (w := fun t => jac (flat 4) (flat 4) f (streak p v t) *ᵥ v)
    (tendsto_pi_nhds.mp hl 0) ?_ (hg.comp hl) hd (by simpa) hv ?_
  · filter_upwards [hs] with t ht
    have hd := ((cdAt_iff_contDiffAt (flat 4) (flat 4)).mp (h.cdAt_one ht.1)).differentiableAt
      (by decide)
    rw [jac_mulVec]
    let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    exact L.hasFDerivAt.comp_hasDerivAt t
      (hd.hasFDerivAt.comp_hasDerivAt _ (streak_deriv _))
  · refine ((hc.cd_g.continuousAt.tendsto.comp (streak_limit (v := v))).bil tendsto_const_nhds
      tendsto_const_nhds).congr' ?_
    filter_upwards [hs] with t ht
    simp only [Function.comp_apply]
    rw [bil_smul_smul, h.bil ht.1, show (phys c).mat = c.physical from rfl,
      Cartan.Cap.physical, smul_bil, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ ht.2.ne')]

variable {M : Mfd 4} {W : Set M} {f : V 4 → M} {g : Lor M}

private lemma no_limit {x : M}
    (hc : c.Vacuum ∞ p) (hz : c.Ω p = 0) (hv : bil (c.g p) v v < 0)
    (hs : ∀ᶠ t in 𝓝[<] 0, streak p v t ∈ U ∧ 0 < c.Ω (streak p v t))
    (h : (phys c).LocalIso g ∞ U W f) (hg : g.Regular ∞ W)
    (hl : Tendsto (f ∘ streak p v) (𝓝[<] 0) (𝓝 x)) (hx : x ∈ W) : False := by
  obtain ⟨e, hx, he, ez, ec, flat⟩ := hg.exists_flatChart hx
  refine no_flat_limit hc hz hv ?_
    ((g.isoEmb_chart ec).toLocalIso.comp
      (h.mono (h.continuousOn.isOpen_inter_preimage h.isOpen e.open_source)
        inter_subset_left (fun _ h => h.2))) ?_ ?_
  · filter_upwards [hs, hl.eventually_mem (e.open_source.mem_nhds hx)] with t ht hm
    exact ⟨⟨ht.1, hm⟩, ht.2⟩
  · rw [← ez]
    exact (e.continuousAt hx).tendsto.comp hl
  · rw [← show (g.inChart e).mat 0 = eta 4 from congrArg Cone.g flat]
    exact ((hg.inChart ec he).contDiffAt (ez ▸ e.map_source hx)).continuousAt

lemma causal_iff (hp : 0 < c.Ω p) :
    (phys c).causal p v ↔ (conformal c).causal p v := by
  change (Cone.ofSlice ((c.Ω p)⁻¹^2 • c.g p)).causal v ↔ _
  have h := pow_pos (inv_pos.mpr hp) 2
  rw [Cone.ofSlice_smul h, Cone.scale_causal _ h]
  rfl

lemma streak_lingers {A : V 4 → Prop} (ha : ∀ᶠ x in 𝓝 p, A x) (v : V 4) :
    ∃ a < 0, ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc a 0, A (streak q v t) := by
  have h : Tendsto (fun z : V 4 × ℝ => streak z.1 v z.2) (𝓝 (p, 0)) (𝓝 p) := by
    simpa using! (continuous_fst.add (continuous_snd.smul (continuous_const (y := v)))).tendsto
      (p, (0 : ℝ))
  obtain ⟨S, hS, T, hT, e⟩ := mem_nhds_prod_iff.mp (h.eventually ha)
  obtain ⟨a, b, ⟨ha, hb⟩, he⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  obtain ⟨d, hd, hd'⟩ := exists_between ha
  refine ⟨d, hd', ?_⟩
  filter_upwards [hS] with q hq t ht
  exact e (a := (q, t)) ⟨hq, he ⟨hd.trans_le ht.1, ht.2.trans_lt hb⟩⟩

/-- Timelike segments in U ending at p and at any nearby interior point.
Only their position is required; cone control follows after shortening. -/
def Trail (c : Cartan.Cap) (U : Set (V 4)) (p : V 4) : Prop :=
  ∃ v, (conformal c).time p v ∧
    ∃ a < 0, ∀ᶠ q in 𝓝 p, q ∈ insert p U → MapsTo (streak q v) (Ico a 0) U

lemma Trail.approaches (h : Trail c U p) : p ∈ closure U := by
  obtain ⟨v, _, a, ha, he⟩ := h
  exact mem_closure_of_tendsto streak_limit
    (mem_of_superset (Ico_mem_nhdsLT ha) (he.self_of_nhds (.inl rfl)))

lemma eventually_causal (hc : c.Vacuum ∞ p) (hv : (conformal c).time p v) :
    ∀ᶠ q in 𝓝 p, (conformal c).causal q v := by
  filter_upwards [hc.sliced, (hc.cd_g.continuousAt.tendsto.bil tendsto_const_nhds
    tendsto_const_nhds).eventually_lt_const hv.1] with q hs h
  exact hs.causal_iff.mpr ⟨h.le, hv.2.le⟩

variable [Lor.PathTheory]

private lemma streak_path (h : (phys c).LocalIso g ∞ U W f)
    (hpos : ∀ q ∈ U, 0 < c.Ω q) {I : Set ℝ} (hm : MapsTo (streak p v) I U)
    (hv : ∀ t ∈ I, (conformal c).causal (streak p v t) v) :
    g.CausalOn (f ∘ streak p v) I := by
  refine (Lor.CausalOn.of_deriv (fun _ _ => (streak_deriv _).differentiableAt) ?_).map
    (fun _ ht => h.cdAt_one (hm ht))
    (fun _ ht _ => (h.causal_iff (hm ht)).mpr)
  intro t ht
  rw [(streak_deriv t).deriv, causal_iff (hpos _ (hm ht))]
  exact hv t ht

lemma Trail.escape [Lor.LimitAPI] (ht : Trail c U p)
    (hc : c.Vacuum ∞ p) (hz : c.Ω p = 0)
    (h : (phys c).LocalIso g ∞ U W f) (hpos : ∀ q ∈ U, 0 < c.Ω q)
    (hg : g.Regular ∞ W) (hw : g.GH W)
    {K : Set M} (hk : IsCompact K) (hs : K ⊆ W) :
    ∀ᶠ q in 𝓝[U] p, f q ∉ K := by
  by_contra! hf
  obtain ⟨v, hv, b, hb, hU⟩ := ht
  obtain ⟨d, hd, hC⟩ := streak_lingers (eventually_causal hc hv) v
  let a := max b d
  have ha : a < 0 := max_lt hb hd
  have hm : MapsTo (streak p v) (Ico a 0) U :=
    fun _ h => hU.self_of_nhds (.inl rfl) ⟨(le_max_left ..).trans h.1, h.2⟩
  let y := f ∘ streak p v
  have ym : MapsTo y (Ico a 0) W := h.mapsTo.comp hm
  have yp : g.CausalOn y (Ico a 0) :=
    streak_path h hpos hm (fun _ h =>
      hC.self_of_nhds _ ⟨(le_max_right ..).trans h.1, h.2.le⟩)
  have tail : MapsTo y (Ico a 0) (g.past W K) := by
    intro t ht
    apply hw.relClosed_past hk hs
    refine ⟨ym ht, mem_closure_iff_frequently.mpr ?_⟩
    have hl : Tendsto (fun q => f (streak q v t)) (𝓝[U] p) (𝓝 (y t)) :=
      (h.continuousAt (hm ht)).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_id.add continuous_const).tendsto p))
    apply hl.frequently
    apply (hf.and_eventually (eventually_mem_nhdsWithin.and
      ((hU.and hC).filter_mono nhdsWithin_le_nhds))).mono
    rintro q ⟨hq, hqU, hU, hC⟩
    have hm : MapsTo (streak q v) (Icc t 0) U := by
      intro s hs
      rcases hs.2.eq_or_lt with rfl | lt
      · rwa [streak_zero]
      exact hU (.inr hqU) ⟨(le_max_left ..).trans (ht.1.trans hs.1), lt⟩
    exact ⟨f (streak q v 0), by rwa [streak_zero],
      (streak_path h hpos hm (fun s hs =>
        hC s ⟨(le_max_right ..).trans (ht.1.trans hs.1), hs.2⟩)).causal ht.2.le
        (h.mapsTo.comp hm)⟩
  have dia := hw.diamond isCompact_singleton
    (singleton_subset_iff.mpr (ym ⟨le_rfl, ha⟩)) hk hs
  have lim := hw.strong.tendsto_upper yp ordConnected_Ico ym dia
    (fun _ hx => Lor.future_subset hx.1)
  rw [upperEnd_Ico ha] at lim
  obtain ⟨x, hx, hl⟩ := lim (Eventually.frequently (mem_of_superset (Ico_mem_nhdsLT ha) fun t ht =>
    ⟨⟨_, rfl, yp.causal_of_le ym ht.1 (fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩)⟩, tail ht⟩))
  exact no_limit hc hz hv.1 (mem_of_superset (Ico_mem_nhdsLT ha) fun _ ht =>
    ⟨hm ht, hpos _ (hm ht)⟩) h hg hl (Lor.future_subset hx.1)

end

/-! ## A geometric criterion -/

def depth (b : Box) (p : V 4) := p 0 - base b (sp p) 0
def radius (p : V 4) := rad (sp p)

/-- A local barrier with U on its strictly negative side. -/
def Barrier (c : Cartan.Cap) (U : Set (V 4)) (p : V 4) :=
  ∃ φ : V 4 → ℝ, ContinuousAt φ p ∧ φ p = 0 ∧
    ∀ᶠ q in 𝓝 p, q ∈ U → φ q < 0 ∧ (conformal c).WTimeAt φ q

/-- Two optical functions in the far region. -/
def Optics (c : Cartan.Cap) (U : Set (V 4)) :=
  ∃ R > 0, ∃ Y : V 4 → ℝ, ∀ p ∈ U, R ≤ radius p →
    (conformal c).WTimeAt Far.t p ∧
    (conformal c).WTimeAt (fun q => -Y q) p ∧ 0 < Y p ∧ Y p * radius p ≤ 3

/-- Geometry on K (closed) with physical part U (open; not including
any boundary). -/
structure Scene (s : AFSeed) (i : Bool) (b : Box) (c : Cartan.Cap)
    (K U : Set (V 4)) (δ : ℝ) : Prop where
  compact (R) : IsCompact (K ∩ {p | radius p ≤ R})
  isOpen : IsOpen U
  sub : U ⊆ K
  vac {p} : p ∈ K → ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q
  nonneg {p} : p ∈ K → 0 ≤ c.Ω p
  pos {p} : p ∈ U → 0 < c.Ω p
  cd : ContDiff ℝ ∞ (base b)
  floor {p} : p ∈ U → -δ < depth b p
  fill {p} : p ∈ K → -δ < depth b p → depth b p ≤ 0 → p ∈ U
  temp {p} : p ∈ U → depth b p ≤ 0 → (conformal c).TemporalAt (depth b) p
  optics : Optics c U
  barrier {p} : p ∈ K → 0 ≤ depth b p → p ∉ U → Barrier c U p
  box {p} : p ∈ b.K →
    c.g =ᶠ[𝓝 p] b.c.g ∧ c.Ω =ᶠ[𝓝 p] b.c.Ω
  outer {p} : p ∈ wedge b →
    c.g =ᶠ[𝓝 p] (edge 1 b.R).g ∧ c.Ω =ᶠ[𝓝 p] (edge 1 b.R).Ω
  horizontal (x) : base b x ∈ patch b c
  includes : patch b c ⊆ U
  halo_in : halo b ⊆ K ∩ {p | 0 ≤ depth b p}
  complete : i = true → K ∩ {p | 0 ≤ depth b p} ⊆ halo b
  overlap {p} : p ∈ halo b →
    ∀ᶠ q in 𝓝 p, q ∈ U ↔ 0 < c.Ω q ∧
      (i = true → p = b.v → 0 ≤ gradUp c.g c.Ω q 0)
  trail_near {p} : p ∈ halo b → ∀ᶠ q in 𝓝 p, q ∈ K → q ∉ U →
    c.Ω q = 0 ∧ Trail c U q
  outflow {p} : p ∈ halo b → c.Ω p = 0 → (i = true → p ≠ b.v) →
    Outflow c c.Ω p
  data : (bulk i c).data (base b) = s.d

variable {s : AFSeed} {i : Bool} {b : Box} {c : Cartan.Cap}
  {K U : Set (V 4)} {δ : ℝ} {p q : V 4}

@[simp] lemma sp_base (x) : sp (base b x) = x := sp_tx ..

@[simp] lemma depth_base (x) : depth b (base b x) = 0 := by simp [depth]

lemma base_range : p ∈ range (base b) ↔ depth b p = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact depth_base _
  · intro h
    refine ⟨sp p, ?_⟩
    have ht := (sub_eq_zero.mp h)
    calc
      base b (sp p) = tx (p 0) (sp p) := by rw [ht]; rfl
      _ = p := by simp

lemma cont_sp : Continuous (sp : V 4 → V 3) :=
  continuous_pi fun _ => continuous_apply _

lemma cont_radius : Continuous radius := continuous_rad.comp cont_sp

namespace Scene
variable (h : Scene s i b c K U δ)
include h

private lemma trail (hp : p ∈ halo b) (hz : c.Ω p = 0) : Trail c U p :=
  ((h.trail_near hp).self_of_nhds (h.halo_in hp).1 (fun hu => (h.pos hu).ne' hz)).2

private lemma cont : Continuous (depth b) := (continuous_apply 0).sub
  ((continuous_apply 0).comp (h.cd.continuous.comp cont_sp))

private lemma base_mem (x) : base b x ∈ U := h.includes (h.horizontal x)

private lemma good : (conformal c).GoodOn K :=
  Lor.goodOn_ofSlice (fun _ hp => (h.vac hp).self_of_nhds.sliced.self_of_nhds)
    fun _ hp => (h.vac hp).self_of_nhds.cd_g.continuousAt.continuousWithinAt

private lemma ricci : (phys c).RicciFlat ∞ U := by
  have H {p} (hp : p ∈ U) := (h.vac (h.sub hp)).self_of_nhds
  refine ⟨Lor.regular_ofSlice ?_ h.isOpen ?_, ?_⟩
  · exact fun p hp =>
      (sliced_smul_iff (pow_pos (inv_pos.mpr (h.pos hp)) 2)).mpr (H hp).sliced.self_of_nhds
  · exact fun p hp =>
      ((((H hp).cd_Ω.inv (h.pos hp).ne').pow 2).smul (H hp).cd_g).contDiffWithinAt
  · intro p hp
    rw [Mfd.ricci_flat]
    exact (H hp).ricci.self_of_nhds (h.pos hp).ne'

private lemma strong [Lor.LimitAPI] : (conformal c).StronglyCausal K :=
  (Lor.temporalOn_ofSlice (fun _ hp =>
    (h.vac hp).self_of_nhds.sliced.self_of_nhds)).stronglyCausal h.good

private lemma change (hp : (phys c).Causal U p q) : (conformal c).Causal U p q :=
  hp.change fun _ hp _ => (causal_iff (h.pos hp)).mp

private lemma rising [Lor.PathTheory] (hp : (conformal c).Causal U p q) :
    depth b q ≤ 0 → p = q ∨ depth b p < depth b q := by
  apply hp.of_local (fun x y => depth b y ≤ 0 → x = y ∨ depth b x < depth b y)
  · intro x y z xy yz hz
    rcases yz hz with rfl | lt
    · exact xy hz
    right
    rcases xy (lt.le.trans hz) with rfl | lt'
    · exact lt
    · exact lt'.trans lt
  intro x hx
  rcases le_or_gt (depth b x) 0 with le | gt
  · have e := (h.temp hx le).eventually (h.good.mono h.sub) hx
    rw [h.isOpen.nhdsWithin_eq hx] at e
    refine ⟨_, e, fun y z yz _ => or_iff_not_imp_left.mpr fun ne =>
      yz.temporal_lt (h.good.mono (inter_subset_left.trans h.sub)) (fun _ hp => hp.2) ne⟩
  exact ⟨_, h.cont.continuousAt.eventually_const_lt gt,
    fun _ _ hp le => (hp.right_mem.2.not_ge le).elim⟩

private lemma acausal [Lor.PathTheory] : (phys c).Acausal U (range (base b)) := by
  rintro x hx y hy z xz zy
  rw [base_range] at hx hy
  have hz : depth b z ≤ 0 := by
    rcases h.rising (h.change zy) hy.le with rfl | lt
    · exact hy.le
    exact lt.le.trans hy.le
  exact (h.rising (h.change xz) hz).resolve_right (not_lt.mpr (hz.trans hx.ge))

private lemma radius_bound :
    ∃ r, ∀ {p q}, (conformal c).Causal U p q → radius q ≤ max r (radius p) := by
  obtain ⟨R, hR, Y, e⟩ := h.optics
  obtain ⟨r, hr⟩ := exists_gt R
  refine ⟨r, fun hp => hp.of_local (fun p q => radius q ≤ max r (radius p))
    (fun a b => b.trans (max_le (le_max_left ..) a)) ?_⟩
  intro x hx
  rcases lt_or_ge (radius x) r with lt | ge
  · exact ⟨_, cont_radius.continuousAt.eventually_lt_const lt,
      fun _ _ hp => hp.right_mem.2.le.trans (le_max_left ..)⟩
  refine ⟨_, cont_radius.continuousAt.eventually_const_lt (hr.trans_le ge), ?_⟩
  intro p q hp
  have := hp.test_le fun y hy => (e _ hy.1 hy.2.le).1
  exact le_max_of_le_right
    ((Real.log_le_log_iff (hR.trans hp.right_mem.2) (hR.trans hp.left_mem.2)).mp
      (neg_le_neg_iff.mp this))

private lemma past_returns {x : ℝ → V 4} (hx : (conformal c).Line U x) :
    ∃ R, ∃ᶠ t in atBot, radius (x t) ≤ R := by
  obtain ⟨R, hR, Y, e⟩ := h.optics
  by_contra! n
  obtain ⟨t, ht⟩ := eventually_atBot.mp (n R)
  have pos := (e _ (hx.mem t) (ht t le_rfl).le).2.2.1
  obtain ⟨s, hs, big⟩ := ((eventually_le_atBot t).and (n (3 / Y (x t)))).exists
  have mono := hx.causalOn.test_le _ hs (subset_univ _)
    (fun u hu => (e _ (hx.mem u) (ht u hu.2).le).2.1)
  exact ((div_lt_iff₀' pos).mp big).not_ge
    ((mul_le_mul_of_nonneg_right (neg_le_neg_iff.mp mono) (hR.trans (ht s hs)).le).trans
      (e _ (hx.mem s) (ht s hs).le).2.2.2)

variable [Lor.LimitAPI]

private lemma line_neg {x : ℝ → V 4} (hx : (conformal c).Line U x) :
    ∃ t, depth b (x t) < 0 := by
  obtain ⟨R, hR⟩ := h.past_returns hx
  have hm {t} := h.sub (hx.mem t)
  have l := h.strong.tendsto_lower hx.causalOn ordConnected_univ
    (fun _ _ => hm) (h.compact R) inter_subset_left
  rw [lowerEnd_univ] at l
  obtain ⟨p, hp, hlim⟩ := l (hR.mono fun _ h => ⟨hm, h⟩)
  suffices depth b p < 0 from
    ((h.cont.continuousAt.tendsto.comp hlim).eventually_lt_const this).exists
  by_contra! nn
  obtain ⟨φ, hc, hz, hb⟩ := h.barrier hp.1 nn (fun h => hx.past p h hlim)
  obtain ⟨t, ht⟩ := eventually_atBot.mp (hlim.eventually hb)
  apply (ht t le_rfl (hx.mem _)).1.not_ge
  rw [← hz]
  exact le_of_tendsto (hc.tendsto.comp hlim) ((eventually_le_atBot t).mono fun _ hs =>
    hx.causalOn.test_le _ hs (subset_univ _) fun _ hu => (ht _ hu.2 (hx.mem _)).2)

private lemma line_pos {x : ℝ → V 4} (hx : (conformal c).Line U x) :
    ∃ t, 0 < depth b (x t) := by
  by_contra! nn
  obtain ⟨r, hr⟩ := h.radius_bound
  have l := h.strong.tendsto_upper hx.causalOn ordConnected_univ
    (fun _ _ => h.sub (hx.mem _)) (h.compact (max r (radius (x 0)))) inter_subset_left
  rw [upperEnd_univ] at l
  obtain ⟨p, hp, hlim⟩ := l ((eventually_ge_atTop 0).frequently.mono fun _ ht =>
    ⟨h.sub (hx.mem _), hr (hx.causal ht)⟩)
  have lim := h.cont.continuousAt.tendsto.comp hlim
  refine hx.future p (h.fill hp.1 ((h.floor (hx.mem 0)).trans_le ?_)
    (le_of_tendsto lim (.of_forall nn))) hlim
  exact ge_of_tendsto lim ((eventually_ge_atTop 0).mono fun _ ht =>
    hx.causalOn.test_le _ ht (subset_univ _) fun _ _ =>
      (h.temp (hx.mem _) (nn _)).wTimeAt)

variable [Lor.PathTheory]

private lemma cauchy : (phys c).Cauchy U (range (base b)) := by
  refine ⟨range_subset_iff.mpr h.base_mem, h.acausal, fun x hx => ?_⟩
  have hx' : (conformal c).Line U x := {hx with
    causalOn := hx.causalOn.change fun _ _ _ => (causal_iff (h.pos (hx.mem _))).mp}
  obtain ⟨t, ht⟩ := h.line_neg hx'
  obtain ⟨u, hu⟩ := h.line_pos hx'
  obtain ⟨a, _, ha⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ u)
    (h.cont.comp hx.continuous).continuousOn ⟨ht.le, hu.le⟩
  exact ⟨a, base_range.mpr ha⟩

private lemma dev (hs : s.Static) : (bulk i c).Dev U (base b) := by
  have hb : (bulk i c).RicciFlat ∞ U := by
    cases i
    · exact h.ricci
    · exact ⟨h.ricci.toRegular.reverse, h.ricci.ricci⟩
  refine {hb with
    connected := h.cauchy.isConnected h.ricci.toGoodOn h.isOpen
      (isConnected_range h.cd.continuous)
    cd := ?_
    embedding := .of_leftInverse (fun _ => sp_base _) cont_sp h.cd.continuous
    spacelike := ?_
    cauchy := ?_}
  · exact fun _ _ => (cdAt_iff_contDiffAt (flat 3) (flat 4)).mpr h.cd.contDiffAt
  · rw [h.data]
    exact fun x => (hs.vac x).pos
  · cases i
    · exact h.cauchy
    · exact h.cauchy.reverse

/-! ## Covering the whole initial side -/

variable {M : Mfd 4} {W : Set M} {g : Lor M} {f : V 4 → M}

omit [Lor.LimitAPI] [Lor.PathTheory] in
private lemma patch_iff (hi : i = true) (hp : p ∈ U) :
    p ∈ patch b c ↔ 0 ≤ depth b p :=
  ⟨fun h' => (h.halo_in h'.1).2,
    fun hn => ⟨h.complete hi ⟨h.sub hp, hn⟩, h.pos hp⟩⟩

private lemma patch_future (hp : p ∈ patch b c) :
    p ∈ (phys c).future U (range (base b)) := by
  rcases h.cauchy.past_or_future h.ricci.toGoodOn h.isOpen (h.includes hp)
    with ⟨q, hq, pq⟩ | done
  · rw [base_range] at hq
    have eq := (h.rising (h.change pq) hq.le).resolve_right
      (not_lt.mpr (hq.le.trans (h.halo_in hp.1).2))
    exact eq.symm ▸ ⟨q, base_range.mpr hq, .refl pq.right_mem⟩
  exact done

omit h [Lor.LimitAPI] in
private lemma maps_causal (hf : (phys c).IsoEmb g ∞ U W f)
    (pq : (phys c).Causal U p q) : g.Causal W (f p) (f q) :=
  pq.map hf.mapsTo (fun _ => hf.toLocalIso.cdAt_one)
    (fun _ hp _ => (hf.toLocalIso.causal_iff hp).mpr)

private lemma side (hi : i = true) (hf : (phys c).IsoEmb g ∞ U W f)
    (ha : g.Acausal W (range (f ∘ base b))) (hp : p ∈ U) :
    f p ∈ g.future W (range (f ∘ base b)) ↔ p ∈ patch b c := by
  refine ⟨fun e => (h.patch_iff hi hp).mpr ?_, fun hh => ?_⟩
  · rcases h.cauchy.past_or_future h.ricci.toGoodOn h.isOpen hp
      with ⟨_, ⟨x, rfl⟩, px⟩ | ⟨x, hx, xp⟩
    · obtain ⟨y, hy⟩ := ha.mem_of_future_of_past e ⟨_, ⟨x, rfl⟩, maps_causal hf px⟩
      rw [← hf.injOn (h.base_mem y) hp hy, depth_base]
    · by_contra! n
      rcases h.rising (h.change xp) n.le with rfl | lt
      · exact n.ne (base_range.mp hx)
      exact (lt.trans n).ne (base_range.mp hx)
  obtain ⟨_, ⟨x, rfl⟩, e⟩ := h.patch_future hh
  exact ⟨_, ⟨x, rfl⟩, maps_causal hf e⟩

/-- Compactness comes from the shadow on the initial surface
(to control the spatial end) and escape (to handle Scri). -/
private lemma precompact (hi : i = true) (hf : (phys c).IsoEmb g ∞ U W f)
    (hg : g.Dev W (f ∘ base b)) {L : Set M} (hc : IsCompact L) (hs : L ⊆ W) :
    IsCompact (patch b c ∩ f ⁻¹' L) := by
  have hk : IsCompact ((f ∘ base b) ⁻¹' g.past W L) := by
    rw [hg.embedding.isCompact_iff, image_preimage_eq_inter_range]
    exact hg.cauchy.isCompact_past_inter hg.toGoodOn hg.isOpen hc hs
  obtain ⟨R, hr⟩ := hk.bddAbove_image (cont_radius.comp h.cd.continuous).continuousOn
  obtain ⟨r, hr'⟩ := h.radius_bound
  have sub : patch b c ∩ f ⁻¹' L ⊆ K ∩ {p | radius p ≤ max r R} := by
    rintro p ⟨hp, hp'⟩
    obtain ⟨_, ⟨x, rfl⟩, xp⟩ := h.patch_future hp
    exact ⟨h.sub (h.includes hp),
      (hr' (h.change xp)).trans
        (max_le_max_left _ (hr ⟨x, ⟨_, hp', maps_causal hf xp⟩, rfl⟩))⟩
  refine (h.compact _).of_isClosed_subset (isClosed_of_closure_subset ?_) sub
  intro p hp
  have hpK := (closure_minimal sub (h.compact _).isClosed hp).1
  have hd : 0 ≤ depth b p :=
    closure_minimal (fun _ hq => (h.halo_in hq.1.1).2) (isClosed_le continuous_const h.cont) hp
  have halo := h.complete hi ⟨hpK, hd⟩
  rcases (h.nonneg hpK).eq_or_lt with eq | pos
  · have ev := (h.trail halo eq.symm).escape (h.vac hpK).self_of_nhds eq.symm
      hf.toLocalIso (fun _ => h.pos) hg.toRegular
      (hg.cauchy.gh hg.toGoodOn hg.isOpen) hc hs
    obtain ⟨_, ⟨hq, hq'⟩, ne⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually
      (eventually_nhdsWithin_iff.mp ev)).exists
    exact (ne (h.includes hq) hq').elim
  · have hp' := h.includes ⟨halo, pos⟩
    exact ⟨⟨halo, pos⟩, hc.isClosed.closure_subset (mem_closure_iff_frequently.mpr
      ((hf.toLocalIso.continuousAt hp').tendsto.frequently
        ((mem_closure_iff_frequently.mp hp).mono fun _ hq => hq.2)))⟩

private lemma coverage (hi : i = true) (hf : (phys c).IsoEmb g ∞ U W f)
    (hg : g.Dev W (f ∘ base b)) :
    f '' patch b c = g.future W (range (f ∘ base b)) := by
  have e {p} := h.side (p := p) hi hf hg.cauchy.acausal
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact (e (h.includes hp)).mpr hp
  -- Follow a causal path to the point.
  rintro _ ⟨_, ⟨x, rfl⟩, y, hy, ym, hx, rfl⟩
  let L := y '' Icc 0 1
  have hc : IsCompact L := isCompact_Icc.image_of_continuousOn hy.continuousOn
  have hl : L ⊆ g.future W (range (f ∘ base b)) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, ⟨x, hx.symm⟩, hy.causal_of_le ym ht.1 (Icc_subset_Icc le_rfl ht.2)⟩
  have hv := (h.precompact hi hf hg hc ym.image_subset).image_of_continuousOn
    (hf.toLocalIso.continuousOn.mono (inter_subset_left.trans h.includes))
  by_contra n
  obtain ⟨z, hz, ⟨p, hp, rfl⟩, ne⟩ := (isPreconnected_Icc.image _ hy.continuousOn) _ _
    hf.toLocalIso.isOpen_image hv.isClosed.isOpen_compl
    (fun z _ => or_iff_not_imp_right.mpr (fun nn =>
      image_mono (inter_subset_left.trans h.includes) (not_not.mp nn)))
    ⟨_, ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩, _, h.base_mem x, hx.symm⟩
    ⟨_, ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩, fun hy => n (image_mono inter_subset_left hy)⟩
  exact ne ⟨_, ⟨(e hp).mp (hl hz), hz⟩, rfl⟩

private lemma escapes (hf : (phys c).IsoEmb g ∞ U W f)
    (hg : g.Dev W (f ∘ base b)) (hp : p ∈ halo b) :
    ∀ᶠ q in 𝓝 p, q ∉ U → ∀ L, IsCompact L → L ⊆ W → ∀ᶠ x in 𝓝[U] q, f x ∉ L := by
  filter_upwards [h.trail_near hp] with q near hn L hc hs
  by_cases e : q ∈ K
  · exact (near e hn).2.escape (h.vac e).self_of_nhds (near e hn).1 hf.toLocalIso
      (fun _ => h.pos) hg.toRegular (hg.cauchy.gh hg.toGoodOn hg.isOpen) hc hs
  · obtain ⟨R, lt⟩ := exists_gt (radius q)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [cont_radius.continuousAt.eventually_lt_const lt,
      (h.compact R).isClosed.isOpen_compl.mem_nhds (x := q) (fun h => e h.1)]
      with x lt ne hx using (ne ⟨h.sub hx, lt.le⟩).elim

omit h in
private lemma reverse {σ : V 3 → M} (hg : g.Dev W σ) : g.reverse.Dev W σ where
  toRegular := hg.toRegular.reverse
  ricci := hg.ricci
  connected := hg.connected
  cd := hg.cd
  embedding := hg.embedding
  spacelike := hg.spacelike
  cauchy := hg.cauchy.reverse

private lemma embeds (hf : (bulk i c).IsoEmb g ∞ U W f)
    (hg : g.Dev W (f ∘ base b)) : Embeds i b c U g W (f ∘ base b) f := by
  cases i
  · exact ⟨hf, rfl, h.escapes hf hg, by simp⟩
  have hr : (phys c).IsoEmb g.reverse ∞ U W f := by
    rw [← (phys c).reverse_reverse]
    exact hf.reverse
  refine ⟨hf, rfl, h.escapes hr (reverse hg), fun _ => ?_⟩
  rw [h.coverage rfl hr (reverse hg), Lor.reverse_future]

lemma fits [Cau.DevAPI] (hs : s.Static) : Fits s i b := by
  refine ⟨c, U, ⟨h.box, h.outer, fun hp => h.nonneg (h.halo_in hp).1,
    fun hp => h.vac (h.halo_in hp).1, h.horizontal, h.includes, h.pos, h.overlap,
    ?_, h.outflow, h.dev hs, h.data⟩, ?_⟩
  · intro p hp
    rcases (h.nonneg (h.halo_in hp).1).eq_or_lt with eq | pos
    · exact (h.trail hp eq.symm).approaches
    · exact subset_closure (h.includes ⟨hp, pos⟩)
  intro _ _ _ _ hg eq
  obtain ⟨f, hf, rfl⟩ := hg.terminal (h.dev hs) (h.data.trans eq.symm)
  exact ⟨f, h.embeds hf hg.toDev⟩

end Scene

end

/-!
# Local geometry and the top margin

The compact box begins with a `Crown`: the local inequalities,
positive outgoing behavior at Scri (with a vertex case),
and a phase giving a spacelike top in the window test (no
top for quiet past). This can be transferred to matched germs
and then widened (`Margin`): the conditions at the top persist
when slightly decreasing the phase threshold, and the widened
Crown is identical at the bottom.

The other main ingredients here are barriers and trail
(timelike entry) for a Scri `Rim`.

* By the conformal law the squared norm of the normal is a
  continuous factor times Ω; the factor is strictly negative
  at a tip.
* Tilt the defining function by a time-dependent multiplier
  to get a barrier: negative inside, zero at the point,
  increasing on causal vectors inside.
* For trail, take a constant future timelike vector `v`.
  Near a tip, Ω has strictly positive second derivative
  along these lines, and in the physical region the cone
  selector is exactly nonpositivity of dΩ(v), by the same law.
  Thus on a short backwards segment, Ω is positive, its
  v-derivative negative.
-/

section

variable {c : Cartan.Cap} {p v : V 4} {U : Set (V 4)} {f : V 4 → ℝ}

def normal (c : Cartan.Cap) := gradUp c.g c.Ω

def lead (c : Cartan.Cap) (p : V 4) := normal c p 0

lemma temporal_of (hd : ContDiffAt ℝ 1 f p)
    (pos : ∀ v, (conformal c).causal p v → v ≠ 0 → 0 < fderiv ℝ f p v) :
    (conformal c).TemporalAt f p :=
  ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr hd,
    fun v hv h => by rw [jac_mulVec]; exact pos v hv h⟩

lemma wtime_of (hd : ContDiffAt ℝ 1 f p)
    (pos : ∀ v, (conformal c).causal p v → 0 ≤ fderiv ℝ f p v) :
    (conformal c).WTimeAt f p :=
  ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr hd,
    fun v hv => by rw [jac_mulVec]; exact pos v hv⟩

lemma df (hs : Sliced (c.g p)) (f : V 4 → ℝ) (v) :
    fderiv ℝ f p v = bil (c.g p) v (gradUp c.g f p) := by
  rw [bil, gradUp, mulVec_inv_mulVec₀ hs.det_ne, fderiv_apply_eq_sum_pd]
  rfl

lemma grad_cont (hc : c.Vacuum ∞ p) (hf : ContDiffAt ℝ ∞ f p) :
    ContinuousAt (gradUp c.g f) p := by
  exact (hc.toRegular.isMetricAt.gradUp_contDiffAt hf).continuousAt

lemma lead_cont (hc : c.Vacuum ∞ p) :
    ContinuousAt (lead c) p :=
  ((continuous_apply _).continuousAt).comp (grad_cont hc hc.cd_Ω)

lemma eventually_time {w : V 4 → V 4} (hc : c.Vacuum ∞ p)
    (hw : ContinuousAt w p) (hp : (conformal c).time p (w p)) :
    ∀ᶠ q in 𝓝 p, (conformal c).time q (w q) :=
  ((hc.cd_g.continuousAt.tendsto.bil hw hw).eventually_lt_const hp.1).and
    (((continuous_apply 0).continuousAt.comp hw).eventually_const_lt hp.2)

/-- Top barrier. -/
lemma barrier_top (hc : ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q)
    (hf : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q) (r : ℝ) (hz : f p = r)
    (hn : (conformal c).time p (gradUp c.g f p))
    (hu : ∀ᶠ q in 𝓝 p, q ∈ U → r < f q) :
    Barrier c U p := by
  refine ⟨fun q => r - f q, continuousAt_const.sub hf.self_of_nhds.continuousAt,
    sub_eq_zero.mpr hz.symm, ?_⟩
  filter_upwards [hc, hf, hu, eventually_time hc.self_of_nhds
    (grad_cont hc.self_of_nhds hf.self_of_nhds) hn] with q hq hd hu ht hp
  refine ⟨sub_neg.mpr (hu hp), Lor.TemporalAt.wTimeAt <|
    temporal_of ((ContDiffAt.sub contDiffAt_const hd).of_le (by decide)) (fun v hv ne => ?_)⟩
  have hs := hq.sliced.self_of_nhds
  rw [fderiv_const_sub, neg_apply, neg_pos, df hs]
  exact hs.good.bil_causal_time hv ht ne

structure Tip (c : Cartan.Cap) (p : V 4) : Prop where
  crit : fderiv ℝ c.Ω p = 0
  hess : ∃ b < (0 : ℝ), hessian c.g c.Ω p = b • c.g p

lemma Tip.normal_zero (ht : Tip c p) : normal c p = 0 := by
  unfold normal gradUp
  simp [pd, ht.crit]
  exact Matrix.mulVec_zero _

/-! ## Squared-norm identity -/
section
open scoped RealArith

-- Read off a coefficient from just one spatial component.

private def coeff (c : Cartan.Cap) (p : V 4) :=
  2 * (hessian c.g c.Ω p 1 1 + c.Ω p * schouten c.g p 1 1) / c.g p 1 1

private lemma spatial (hc : c.Vacuum ∞ p) : c.g p 1 1 ≠ 0 := by
  rw [← bil_single (c.g p) 1 1]
  exact (hc.sliced.self_of_nhds.bil_pos (by simp) (by simp)).ne'

private lemma cont_coeff (hc : c.Vacuum ∞ p) : ContinuousAt (coeff c) p := by
  have hg := hc.toRegular.isMetricAt
  have hh := hg.hessian_contDiffAt (r := ∞) hc.cd_Ω
  have hk := hg.schouten_contDiffAt (s := ∞) (by decide)
  exact ((contDiffAt_const.mul ((hh.matrix_elem _ _).add
    (hc.cd_Ω.mul (hk.matrix_elem 1 1)))).div (hc.cd_g.matrix_elem 1 1)
      (spatial hc)).continuousAt
variable [ConformalAPI]

private lemma law_off (hc : c.Vacuum ∞ p) (hz : c.Ω p ≠ 0) :
    bil (c.g p) (normal c p) (normal c p) = coeff c p * c.Ω p := by
  have hg := hc.toRegular.isMetricAt.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)
  have hh := (hc.toRegular.physical_isMetricAt hz).of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)
  have eq : ∀ᶠ q in 𝓝 p, c.g q = c.Ω q ^ 2 • c.physical q := by
    filter_upwards [hc.cd_Ω.continuousAt.eventually_ne hz] with q h
    rw [Cartan.Cap.physical, inv_pow, smul_inv_smul₀ (pow_ne_zero _ h)]
  have e := hg.conformal_schouten hh (hc.cd_Ω.of_le (by decide)) hz eq
  have an : schouten c.physical p = 0 := by
    simpa [hc.ricci.self_of_nhds hz] using hh.schouten_eq_iff 0
  have prod : bil (c.g p) (normal c p) (normal c p) =
      ∑ i, pd i c.Ω p * gradUp c.g c.Ω p i := by
    rw [bil, normal, gradUp, mulVec_inv_mulVec₀ hg.det_ne, dotProduct_comm]
    rfl
  rw [an, zero_sub, ← prod, smul_neg] at e
  have := congrFun (congrFun e 1) 1
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at this
  rw [coeff, div_mul_eq_mul_div, eq_div_iff (spatial hc)]
  rarith [this]

private lemma law (hc : ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q) :
    ∃ a : V 4 → ℝ, ContinuousAt a p ∧
      (c.Ω p = 0 → Tip c p → a p < 0) ∧
      ∀ᶠ q in 𝓝 p, bil (c.g q) (normal c q) (normal c q) = a q * c.Ω q := by
  refine ⟨_, cont_coeff hc.self_of_nhds, ?_, ?_⟩
  · intro hz ht
    obtain ⟨b, hb, he⟩ := ht.hess
    rw [coeff, hz, zero_mul, add_zero, he, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_div_cancel_right₀ _ (spatial hc.self_of_nhds)]
    exact mul_neg_of_pos_of_neg zero_lt_two hb
  · filter_upwards [hc.eventually_nhds] with q neigh
    have h := neigh.self_of_nhds
    have hn : ContinuousAt (normal c) q := grad_cont h h.cd_Ω
    exact tendsto_nhds_unique_of_frequently_eq
      (h.cd_g.continuousAt.tendsto.bil hn hn) ((cont_coeff h).mul h.cd_Ω.continuousAt)
      (((mem_closure_iff_frequently.mp h.dense.self_of_nhds).and_eventually neigh).mono
        fun _ e => law_off e.2 e.1)

lemma null (hc : ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q) (hz : c.Ω p = 0) :
    bil (c.g p) (normal c p) (normal c p) = 0 := by
  obtain ⟨_, _, _, he⟩ := law hc
  rw [he.self_of_nhds, hz, mul_zero]

/-- Description at Scri (`T` marks the vertex). -/
structure Rim (c : Cartan.Cap) (p : V 4) (T : Prop) : Prop where
  vacuum : ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q
  zero : c.Ω p = 0
  outgoing : ¬ T → Outflow c c.Ω p
  tip : T → Tip c p

/-! ## Barrier: tilt the defining function -/

omit [ConformalAPI] in
private lemma tilt {g : Mat 4 4} {n : V 4} {L a C z : ℝ}
    (hs : Sliced g) (hn : 0 ≤ n 0) (hz : 0 < z) (e : bil g n n = a * z)
    (hl : 0 < L) (hc : 0 < C) (ha : L * a < 2 * C * n 0)
    (hv : (Cone.ofSlice g).causal v) (hne : v ≠ 0) :
    L * bil g v n < C * z * v 0 := by
  let t := g⁻¹ *ᵥ Pi.single 0 1
  have dt w : bil g w t = w 0 := (bil_raise_right hs.det_ne ..).trans (single_one_dotProduct ..)
  have neg : t 0 < 0 := by
    rw [show t = g⁻¹.col 0 from Matrix.mulVec_single_one ..]; exact hs.inv_neg
  have pos := mul_pos hc hz
  have time : (Cone.ofSlice g).time (L • n - (C * z) • t) := by
    constructor
    · rw [bil_sub_self hs.isSymm, bil_smul_smul, bil_smul_smul, bil_smul_left,
        bil_smul_right, dt, dt, e]
      exact add_neg (by rarith [ha * hl * hz])
        (mul_neg_of_pos_of_neg (pow_pos pos 2) neg)
    · exact sub_pos.mpr ((mul_neg_of_pos_of_neg pos neg).trans_le (mul_nonneg hl.le hn))
  have h := hs.good.bil_causal_time hv time hne
  change bil g _ _ < 0 at h
  rwa [bil_sub_right, bil_smul_right, bil_smul_right, dt, sub_neg] at h

omit [ConformalAPI] in
private lemma tilt_diff (hc : c.Vacuum ∞ p) (C d : ℝ) (v : V 4) :
    fderiv ℝ (fun q => -((1 - C * (q 0 - d)) * c.Ω q)) p v =
      C * c.Ω p * v 0 - (1 - C * (p 0 - d)) * bil (c.g p) v (normal c p) := by
  let t : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have h : HasFDerivAt (fun q => -((1 - C * (q 0 - d)) * c.Ω q)) _ p :=
    (((((t.hasFDerivAt).sub_const d).const_mul C).const_sub 1).mul
      (hc.cd_Ω.differentiableAt (by decide)).hasFDerivAt).neg
  rw [h.fderiv]
  change -((1 - C * (p 0 - d)) * fderiv ℝ c.Ω p v + c.Ω p * -(C * v 0)) = _
  rw [df hc.sliced.self_of_nhds]
  unfold normal
  rarith

variable {T : Prop}

lemma Rim.barrier (h : Rim c p T)
    (hu : ∀ᶠ q in 𝓝 p, q ∈ U → 0 < c.Ω q ∧ (T → 0 ≤ lead c q)) :
    Barrier c U p := by
  obtain ⟨a, ha, htip, he⟩ := law h.vacuum
  have cont := lead_cont h.vacuum.self_of_nhds
  obtain ⟨C, hC, ult⟩ : ∃ C > 0, a p < 2 * C * lead c p := by
    by_cases ht : T
    · have hz : lead c p = 0 := congrFun (h.tip ht).normal_zero 0
      rw [hz]
      exact ⟨1, zero_lt_one, by simpa using htip h.zero (h.tip ht)⟩
    obtain ⟨C, hC, ult⟩ := exists_gt (max 0 (a p / lead c p)) |>.imp (fun C => max_lt_iff.mp)
    exact ⟨C, hC, (div_lt_iff₀ (h.outgoing ht).1).mp (ult.trans (by rarith [hC]))⟩
  let L (q : V 4) := 1 - C * (q 0 - p 0)
  have one : L p = 1 := by simp [L]
  have cd : ContDiff ℝ ∞ L := contDiff_const.sub
    (contDiff_const.mul ((contDiff_apply ..).sub contDiff_const))
  refine ⟨fun q => -(L q * c.Ω q),
    (cd.continuous.continuousAt.mul h.vacuum.self_of_nhds.cd_Ω.continuousAt).neg,
    by simp [h.zero], ?_⟩
  have hu' : ∀ᶠ q in 𝓝 p, q ∈ U → 0 ≤ lead c q := by
    by_cases ht : T
    · exact hu.mono fun _ e hp => (e hp).2 ht
    filter_upwards [cont.eventually_const_lt (h.outgoing ht).1] with _ h _ using h.le
  filter_upwards [h.vacuum, hu, hu', he,
    (cd.continuous.continuousAt.mul ha).tendsto.eventually_lt
      (cont.tendsto.const_mul (2 * C)) (by rwa [Pi.mul_apply, one, one_mul]),
    cd.continuous.continuousAt.eventually_const_lt (zero_lt_one.trans_eq one.symm)]
    with q hc hu hu' e ult pos hq
  refine ⟨neg_neg_of_pos (mul_pos pos (hu hq).1), Lor.TemporalAt.wTimeAt
    (temporal_of ((cd.contDiffAt.mul hc.cd_Ω).neg.of_le (by decide)) ?_)⟩
  intro v hv ne
  unfold L
  rw [tilt_diff hc]
  exact sub_pos.mpr (tilt hc.sliced.self_of_nhds (hu' hq) (hu hq).1 e pos hC ult hv ne)

/-! ## The trail at Scri -/

private def dir (f : V 4 → ℝ) (v p : V 4) := fderiv ℝ f p v

omit [ConformalAPI] in
private lemma dir_cd (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (dir f v) p :=
  (hf.fderiv_right (by decide)).clm_apply contDiffAt_const

omit [ConformalAPI] in
private lemma tip_second (hc : c.Vacuum ∞ p) (ht : Tip c p) (hv : (conformal c).time p v) :
    0 < dir (dir c.Ω v) v p := by
  obtain ⟨b, hb, he⟩ := ht.hess
  let L : (V 4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hd := ((hc.cd_Ω.fderiv_right (m := ∞) (by decide)).differentiableAt
    (by decide)).hasFDerivAt
  change 0 < fderiv ℝ (L ∘ fderiv ℝ c.Ω) p v
  rw [(L.hasFDerivAt.comp p hd).fderiv]
  have e := bil_hessian (g := c.g) (hc.cd_Ω.of_le (by decide)) v v
  rw [he, smul_bil, ht.crit] at e
  exact (mul_pos_of_neg_of_neg hb hv.1).trans_eq (by simpa using! e)

omit [ConformalAPI] in
private lemma mean {t : ℝ} (ht : t < 0)
    (hf : ∀ s ∈ Icc t 0, ContDiffAt ℝ ∞ f (streak p v s)) :
    ∃ s ∈ Ioo t 0, dir f v (streak p v s) =
      (f p - f (streak p v t)) / (0 - t) := by
  have hd s (hs : s ∈ Icc t 0) : HasDerivAt (f ∘ streak p v) (dir f v (streak p v s)) s :=
    ((hf s hs).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (streak_deriv s)
  simpa only [Function.comp_apply, streak_zero] using exists_hasDerivAt_eq_slope _ _ ht
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))

omit [ConformalAPI] in
private lemma enter (ht : (conformal c).time p v)
    (hv : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ c.Ω q ∧ (¬ T → dir c.Ω v q < 0) ∧
      (T → 0 < dir (dir c.Ω v) v q) ∧ (q ∈ U ↔ 0 < c.Ω q ∧ dir c.Ω v q ≤ 0))
    (hz : c.Ω p = 0) (hn : dir c.Ω v p ≤ 0) : Trail c U p := by
  obtain ⟨a, ha, linger⟩ := streak_lingers hv v
  refine ⟨v, ht, a, ha, ?_⟩
  filter_upwards [linger, hv] with q h hq hmem t ht
  have init : 0 ≤ c.Ω q ∧ dir c.Ω v q ≤ 0 := by
    rcases hmem with rfl | h
    · exact ⟨hz.ge, hn⟩
    · exact (hq.2.2.2.mp h).imp_left LT.lt.le
  have neg s (hs : s ∈ Ico a 0) : dir c.Ω v (streak q v s) < 0 := by
    by_cases vt : T
    swap
    · exact (h s (Ico_subset_Icc_self hs)).2.1 vt
    have sub := Icc_subset_Icc hs.1 (le_refl 0)
    obtain ⟨u, hu, he⟩ := mean hs.2 (fun u hu => dir_cd (v := v) (h u (sub hu)).1)
    have pos := ((h u (sub (Ioo_subset_Icc_self hu))).2.2.1 vt).trans_eq he
    exact (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hs.2)).mp pos)).trans_le init.2
  refine (h t (Ico_subset_Icc_self ht)).2.2.2.mpr ⟨?_, (neg t ht).le⟩
  obtain ⟨u, hu, he⟩ := mean ht.2 (fun u hu => (h u ⟨ht.1.trans hu.1, hu.2⟩).1)
  have lt := he ▸ (neg u ⟨ht.1.trans hu.1.le, hu.2⟩)
  rw [div_lt_iff₀ (sub_pos.mpr ht.2), zero_mul, sub_neg] at lt
  exact init.1.trans_lt lt

lemma Rim.trail (h : Rim c p T)
    (hu : ∀ᶠ q in 𝓝 p, q ∈ U ↔ 0 < c.Ω q ∧ (T → 0 ≤ lead c q)) :
    Trail c U p := by
  have hc := h.vacuum.self_of_nhds
  have hs := hc.sliced.self_of_nhds
  obtain ⟨v, hv⟩ := hs.good.exists_time
  have d := dir_cd (v := v) hc.cd_Ω
  by_cases ht : T
  swap
  · have neg : dir c.Ω v p < 0 := by
      have ho := h.outgoing ht
      rw [dir, df hs]
      exact hs.good.bil_time_causal hv (hs.causal_iff.mpr ⟨ho.2.le, ho.1.le⟩)
        (fun e => ho.1.ne' (congrFun e 0))
    refine enter (T := T) hv ?_ h.zero neg.le
    filter_upwards [h.vacuum, d.continuousAt.eventually_lt_const neg, hu] with q hq neg e
    exact ⟨hq.cd_Ω, fun _ => neg, fun t => (ht t).elim, by simpa [ht, neg.le] using e⟩
  have sec := (dir_cd d).continuousAt.eventually_const_lt (tip_second hc (h.tip ht) hv)
  refine enter (T := T) hv ?_ h.zero (by rw [dir, (h.tip ht).crit]; exact le_rfl)
  obtain ⟨a, ha, ht', he⟩ := law h.vacuum
  filter_upwards [h.vacuum, sec, hu, he,
    ha.eventually_lt_const (ht' h.zero (h.tip ht)), eventually_time hc continuousAt_const hv]
    with q hq sec u e neg hv
  refine ⟨hq.cd_Ω, fun n => (n ht).elim, fun _ => sec, u.trans
    (and_congr_right fun pos => ?_)⟩
  have norm := (e.trans_lt (mul_neg_of_neg_of_pos neg pos)).le
  have hs := hq.sliced.self_of_nhds
  rw [imp_iff_right ht, dir, df hs]
  calc
    0 ≤ lead c q ↔ (Cone.ofSlice (c.g q)).causal (normal c q) :=
      ((hs.causal_iff).trans (and_iff_right norm)).symm
    _ ↔ _ := (hs.good.causal_iff hv).trans (and_iff_right norm)

end

/-! ## A margin at the top -/

def phase (i : Bool) (b : Box) : V 4 → ℝ :=
  if i then fun _ => 1 else b.w

def apex (i : Bool) (b : Box) (p : V 4) := i = true ∧ p = b.v

structure Crown (i : Bool) (b : Box) (c : Cartan.Cap)
    (L : Set (V 4)) (r : ℝ) : Prop where
  compact : IsCompact L
  vacuum {p : V 4} : p ∈ L → ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q
  local_iff {p : V 4} : p ∈ L →
    ∀ᶠ q in 𝓝 p, q ∈ L ↔
      0 ≤ q 0 ∧ 0 ≤ c.Ω q ∧ r ≤ phase i b q ∧ (apex i b p → 0 ≤ lead c q)
  smooth {p : V 4} : p ∈ L → ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (phase i b) q
  top {p : V 4} : p ∈ L → phase i b p = r →
    0 < p 0 ∧ (conformal c).time p (gradUp c.g (phase i b) p)
  apex_spec {p : V 4} : apex i b p → p ∈ L ∧ 0 < p 0 ∧ c.Ω p = 0
  rim {p : V 4} : p ∈ L → c.Ω p = 0 → Rim c p (apex i b p)

structure Margin (i : Bool) (b : Box) (c : Cartan.Cap)
    (L : Set (V 4)) (r : ℝ) : Prop extends Crown i b c L r where
  contains {p : V 4} : p ∈ b.K → p ∈ L ∧ r < phase i b p
  same : i = true → L = b.K

namespace Crown
variable {b : Box} {i : Bool} {L : Set (V 4)} {r : ℝ}

lemma sides (h : Crown i b c L r) (hp : p ∈ L) :
    0 ≤ p 0 ∧ 0 ≤ c.Ω p ∧ r ≤ phase i b p ∧ (apex i b p → 0 ≤ lead c p) :=
  (h.local_iff hp).self_of_nhds.mp hp

private structure Clear (b : Box) (c : Cartan.Cap) (p : V 4) : Prop where
  vacuum : ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q
  smooth : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ b.w q
  original : 0 ≤ p 0 → 0 ≤ c.Ω p → 0 ≤ b.w p → p ∈ b.K
  rim : c.Ω p = 0 → Rim c p (apex false b p)
  top : b.w p ≤ 0 → 0 < p 0 ∧ (conformal c).time p (gradUp c.g b.w p)

variable [ConformalAPI]

private lemma clear (h : Crown false b c b.K 0) (hp : p ∈ b.K) :
    ∀ᶠ q in 𝓝 p, Clear b c q := by
  have no x : ¬ apex false b x := fun e => Bool.false_ne_true e.1
  have hc := (h.vacuum hp).self_of_nhds
  have hs : ContDiffAt ℝ ∞ b.w p := (h.smooth hp).self_of_nhds
  have rim : ∀ᶠ q in 𝓝 p, c.Ω q = 0 → 0 < lead c q := by
    by_cases e : c.Ω p = 0
    · exact ((lead_cont hc).eventually_const_lt ((h.rim hp e).outgoing (no _)).1).mono
        fun _ h _ => h
    exact (hc.cd_Ω.continuousAt.eventually_ne e).mono fun _ ne eq => (ne eq).elim
  have top : ∀ᶠ q in 𝓝 p, b.w q ≤ 0 → 0 < q 0 ∧
      (conformal c).time q (gradUp c.g b.w q) := by
    rcases (h.sides hp).2.2.1.eq_or_lt with eq | pos
    · obtain ⟨ht, hg⟩ := h.top hp eq.symm
      filter_upwards [(continuous_apply 0).continuousAt.eventually_const_lt ht,
        eventually_time hc (grad_cont hc hs) hg] with q ht hg _ using ⟨ht, hg⟩
    exact (hs.continuousAt.eventually_const_lt pos).mono fun _ h le => (h.not_ge le).elim
  filter_upwards [(h.vacuum hp).eventually_nhds, (h.smooth hp).eventually_nhds,
    h.local_iff hp, rim, top] with q hc hs e rim top
  exact ⟨hc, hs, fun t z w => e.mpr ⟨t, z, w, fun a => (no _ a).elim⟩,
    fun z => ⟨hc, z, fun _ => ⟨rim z, null hc z⟩, fun a => (no _ a).elim⟩, top⟩

end Crown

lemma compact_cut {X : Type} [TopologicalSpace X] [T2Space X]
    {L : Set X} (h : IsCompact L) {f : X → ℝ} (hf : ContinuousOn f L) (a) :
    IsCompact (L ∩ {p | a ≤ f p}) :=
  h.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed h.isClosed isClosed_Ici) inter_subset_left

/-- Small collar inside a compactum inherits any property holding
near the edge. -/
lemma collar {X : Type} [TopologicalSpace X]
    {L : Set X} (h : IsCompact L) {f : X → ℝ} (hf : ContinuousOn f L)
    {a : ℝ} {P : X → Prop} (hp : ∀ p ∈ L, f p ≤ a → ∀ᶠ q in 𝓝 p, P q) :
    ∃ ε > a, ∀ p ∈ L, f p ≤ ε → P p := by
  have hc := h.diff (isOpen_interior (s := {q | P q}))
  obtain ⟨b, hb, low⟩ := hc.exists_forall_le' (hf.mono sdiff_subset) (a := a)
    (fun p he => lt_of_not_ge fun le => he.2 (mem_interior_iff_mem_nhds.mpr (hp p he.1 le)))
  obtain ⟨e, ha, he⟩ := exists_between hb
  exact ⟨e, ha, fun p h le =>
    interior_subset (by_contra fun n => he.not_ge ((low p ⟨h, n⟩).trans le))⟩

lemma Crown.margin [ConformalAPI] {i : Bool} {b : Box} (h : Crown i b c b.K 0) :
    ∃ L r, Margin i b c L r := by
  cases i
  swap
  · exact ⟨_, _, h, fun hp => ⟨hp, zero_lt_one⟩, fun _ => rfl⟩
  obtain ⟨N, hc, hn, he⟩ := exists_compact_between h.compact
    (isOpen_interior (s := {p | Crown.Clear b c p}))
    (fun _ hp => mem_interior_iff_mem_nhds.mpr (h.clear hp))
  let A := N ∩ {p | 0 ≤ c.Ω p} ∩ {p | 0 ≤ p 0}
  have hk {p} (hp : p ∈ N) : Crown.Clear b c p := interior_subset (he hp)
  have ha : IsCompact A := compact_cut (compact_cut hc (fun _ hp =>
    (hk hp).vacuum.self_of_nhds.cd_Ω.continuousAt.continuousWithinAt) _)
    (continuous_apply _).continuousOn _
  have hw : ContinuousOn b.w A := fun _ hp =>
    (hk hp.1.1).smooth.self_of_nhds.continuousAt.continuousWithinAt
  obtain ⟨e, pos, wide⟩ := collar ha hw.neg (a := 0) (P := (· ∈ interior N))
    (fun _ hp le => isOpen_interior.mem_nhds (hn
      ((hk hp.1.1).original hp.2 hp.1.2 (neg_nonpos.mp le))))
  have no x : ¬ apex false b x := fun a => Bool.false_ne_true a.1
  refine ⟨A ∩ {p | -e ≤ b.w p}, -e, ⟨compact_cut ha hw _, fun hp =>
    (hk hp.1.1.1).vacuum, ?_, fun hp => (hk hp.1.1.1).smooth, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    filter_upwards [mem_interior_iff_mem_nhds.mp (wide _ hp.1 (neg_le.mp hp.2))] with q hq
    exact ⟨fun ⟨⟨⟨_, z⟩, t⟩, w⟩ => ⟨t, z, w, fun a => (no _ a).elim⟩,
      fun ⟨t, z, w, _⟩ => ⟨⟨⟨hq, z⟩, t⟩, w⟩⟩
  · exact fun hp eq => (hk hp.1.1.1).top (eq.le.trans (neg_nonpos.mpr pos.le))
  · exact fun a => (no _ a).elim
  · exact fun hp => (hk hp.1.1.1).rim
  · intro p hp
    obtain ⟨t, z, w, _⟩ := h.sides hp
    have lt := (neg_neg_of_pos pos).trans_le w
    exact ⟨⟨⟨⟨interior_subset (hn hp), z⟩, t⟩, lt.le⟩, lt⟩
  · simp

/-! ## Box input -/

def signed (i : Bool) (d : Data) : Data :=
  if i then fun x => (d.h x, -d.k x) else d

structure Setup (s : AFSeed) (i : Bool) (b : Box) : Prop where
  seed : s.Static
  radius : s.R ≤ b.R
  leg : Leg ∞ 1 b.R (signed i s.d) b.c b.K
  aligned : Aligned 1 b.R b.c
  bottom {x} : tx 0 x ∈ b.K ↔ rad x ≤ 10 * b.R
  crown : Crown i b b.c b.K 0

lemma setup_quiet {s : AFSeed} {b} (hs : s.Static) (h : s.Quiet b) :
    Setup s true b := by
  obtain ⟨⟨h, al⟩, rad⟩ := h
  refine ⟨hs, rad, h.toLeg, al, h.bottom, h.compact, h.vacuum, ?_,
    fun _ => .of_forall (fun _ => contDiffAt_const), fun _ e => (one_ne_zero e).elim, ?_, ?_⟩
  · intro p hp
    by_cases e : p = b.v
    · subst p
      filter_upwards [h.cone_iff, (continuous_apply 0).continuousAt.eventually_const_lt h.time_pos]
        with q iff pos
      simpa [phase, apex, pos.le] using! iff
    filter_upwards [h.local_iff hp e] with q iff
    simpa [phase, apex, e] using iff
  · rintro p ⟨_, rfl⟩
    exact ⟨h.vertex, h.time_pos, h.Ω_zero⟩
  · refine fun hp he => ⟨h.vacuum hp, he, fun n => h.scri hp (fun e => n ⟨rfl, e⟩) he, ?_⟩
    rintro ⟨_, rfl⟩
    exact ⟨h.crit, h.hess⟩

lemma setup_test {s : AFSeed} {b} (hs : s.Static) (h : s.Test b) :
    Setup s false b := by
  obtain ⟨⟨leg, al, top⟩, rad⟩ := h
  refine ⟨hs, rad, leg, al, top.bottom, top.compact, leg.vacuum, ?_, top.smooth, ?_,
    by simp [apex], ?_⟩
  · intro p hp; simpa [apex, phase] using top.local_iff hp
  · intro p hp e
    obtain ⟨ht, hz, neg⟩ := top.top hp e
    exact ⟨ht, neg, hz⟩
  · exact fun hp he => ⟨leg.vacuum hp, he, fun _ => top.scri hp he, by simp [apex]⟩

/-! ## Transport to glued germs -/

structure Germs (c c' : Cartan.Cap) (p : V 4) : Prop where
  g : c.g =ᶠ[𝓝 p] c'.g
  Ω : c.Ω =ᶠ[𝓝 p] c'.Ω
  d : c.d =ᶠ[𝓝 p] c'.d

variable {c' : Cartan.Cap}

namespace Germs

variable (e : Germs c c' p)
include e

lemma symm : Germs c' c p := ⟨e.g.symm, e.Ω.symm, e.d.symm⟩

lemma near : ∀ᶠ q in 𝓝 p, Germs c c' q := by
  filter_upwards [e.g.eventuallyEq_nhds, e.Ω.eventuallyEq_nhds, e.d.eventuallyEq_nhds]
    with _ g z d using ⟨g, z, d⟩

lemma vacuum (h : ∀ᶠ q in 𝓝 p, c'.Vacuum ∞ q) : ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q := by
  filter_upwards [e.near, h] with _ he h using h.congr he.g he.Ω he.d

lemma grad : gradUp c.g c.Ω p = gradUp c'.g c'.Ω p := by
  simp only [gradUp, e.g.eq_of_nhds, e.Ω.pd_eq]

lemma outflow (h : Outflow c' c'.Ω p) : Outflow c c.Ω p := by
  rwa [Outflow, e.grad, e.g.eq_of_nhds]

lemma rim {T} (h : Rim c' p T) : Rim c p T where
  vacuum := e.vacuum h.vacuum
  zero := e.Ω.eq_of_nhds.trans h.zero
  outgoing n := e.outflow (h.outgoing n)
  tip t :=
    ⟨e.Ω.fderiv_eq.trans (h.tip t).crit, by
      rw [hessian_congr e.g e.Ω, e.g.eq_of_nhds]
      exact (h.tip t).hess⟩

end Germs

lemma Crown.congr {i b L r} (h : Crown i b c' L r) (e : ∀ p ∈ L, Germs c c' p) :
    Crown i b c L r where
  compact := h.compact
  vacuum hp := (e _ hp).vacuum (h.vacuum hp)
  local_iff hp := by
    filter_upwards [h.local_iff hp, (e _ hp).near] with q h eq
    rwa [eq.Ω.eq_of_nhds, lead, normal, eq.grad]
  smooth hp := h.smooth hp
  top {p} hp he := by
    change _ ∧ (Cone.ofSlice (c.g p)).time _
    rw [gradUp, (e _ hp).g.eq_of_nhds]
    exact h.top hp he
  apex_spec a := by
    obtain ⟨hp, hh⟩ := h.apex_spec a
    rw [(e _ hp).Ω.eq_of_nhds]
    exact ⟨hp, hh⟩
  rim hp hz := (e _ hp).rim (h.rim hp ((e _ hp).Ω.eq_of_nhds.symm.trans hz))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.BoxArc
