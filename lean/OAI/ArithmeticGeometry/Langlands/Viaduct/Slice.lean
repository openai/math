module

public import Mathlib.MeasureTheory.Measure.Support
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Focus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn
import OAI.ArithmeticGeometry.Langlands.Viaduct.Joint.Pair
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Reducing pointwise to the aligned case

Main result `Pose.point`, at the bottom.
-/

noncomputable section

/-!
## Concentrating a measure over a fiber while witnessing a strict improvement

A substitute for disintegration; the sample space needn't be standard Borel.
-/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Beacon

open _root_.MeasureTheory Filter Set
open scoped _root_.Topology

variable {Ω K : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K]
  {g : Ω → K} {φ : Ω → ℝ} {m : Measure Ω} [IsProbabilityMeasure m]

omit [T2Space Ω] in
theorem locate (hg : Continuous g) (hφ : Continuous φ) {c : ℝ}
    (h : c < ∫ ω, φ ω ∂m) :
    ∃ k : K, ∀ U ∈ 𝓝 k, ∃ s ⊆ U, IsCompact s ∧ m (g ⁻¹' s) ≠ 0 ∧
      m.real (g ⁻¹' s) * c ≤ ∫ ω in g ⁻¹' s, φ ω ∂m := by
  have le : MeasurableSpace.comap g inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hg.measurable.comap_le
  let f := m[φ | MeasurableSpace.comap g inferInstance]
  have ev : MeasurableSet[MeasurableSpace.comap g inferInstance] {ω | c < f ω} :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  obtain ⟨s, hs, eq⟩ := ev
  have pos : m.map g s ≠ 0 := by
    rw [Measure.map_apply hg.measurable hs, eq]
    intro null
    apply h.not_ge
    rw [← integral_condExp le]
    have bd : ∀ᵐ x ∂m, f x ≤ c := by
      rw [ae_iff]
      simpa only [not_le] using null
    simpa using integral_mono_ae integrable_condExp (integrable_const _) bd
  let ν := (m.map g).restrict s
  obtain ⟨k, hk⟩ : ν.support.Nonempty :=
    Measure.nonempty_support (by simpa [ν] using pos)
  refine ⟨k, fun U hU => ?_⟩
  obtain ⟨V, hsub, hV, v⟩ := mem_nhds_iff.mp hU
  have hv := hV.measurableSet
  have p : 0 < m.map g (V ∩ s) := by
    rw [← Measure.restrict_apply hv]
    exact (ν.mem_support_iff_forall k).mp hk V (hV.mem_nhds v)
  obtain ⟨T, hT, ht, pt⟩ := (hv.inter hs).exists_lt_isCompact p
  rw [Measure.map_apply hg.measurable ht.measurableSet] at pt
  refine ⟨T, fun x hx => hsub (hT hx).1, ht, pt.ne', ?_⟩
  rw [← setIntegral_condExp le
    (hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (show MeasurableSet[MeasurableSpace.comap g inferInstance] (g ⁻¹' T) from
      ⟨_, ht.measurableSet, rfl⟩),
    ← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_mono_on (integrable_const _) integrable_condExp.restrict
    (hg.measurable ht.measurableSet)
  intro x hx
  apply le_of_lt
  exact show x ∈ {ω | c < f ω} by rw [← eq]; exact (hT hx).2

theorem concentrate_raw (hg : Continuous g) (hφ : Continuous φ) {c : ℝ}
    (h : c < ∫ ω, φ ω ∂m) :
    ∃ (k : K) (v : Measure Ω), IsProbabilityMeasure v ∧ (c ≤ ∫ ω, φ ω ∂v) ∧
      ∀ f : Ω → ℝ, Continuous f → ∀ t : ℝ, ∀ V ∈ 𝓝 k,
        (∀ s ⊆ V, IsCompact s →
          (∫ ω in g ⁻¹' s, f ω ∂m) ≤ m.real (g ⁻¹' s) * t) →
        (∫ ω, f ω ∂v) ≤ t := by
  obtain ⟨k, h⟩ := locate hg hφ h
  choose s sub compact mass keep using (fun U : (𝓝 k).sets => h U U.2)
  let T U := g ⁻¹' s U
  let p : (𝓝 k).sets → ProbabilityMeasure Ω := fun U =>
    ⟨(m (T U))⁻¹ • m.restrict (T U), ⟨by
      rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (mass _) (measure_ne_top _ _)⟩⟩
  have scale U (f : Ω → ℝ) :
      m.real (T U) * (∫ ω, f ω ∂(p U : Measure Ω)) = ∫ ω in T U, f ω ∂m := by
    change m.real (T U) * (∫ ω, f ω ∂(m (T U))⁻¹ • m.restrict (T U)) = _
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, Measure.real,
      mul_inv_cancel_left₀ (ENNReal.toReal_pos (mass _) (measure_ne_top _ _)).ne']
  have pos U : 0 < m.real (T U) := ENNReal.toReal_pos (mass _) (measure_ne_top _ _)
  have : (atBot (α := (𝓝 k).sets)).NeBot :=
    atBot_neBot_iff.mpr ⟨⟨_, univ_mem⟩, ⟨fun U V =>
      ⟨⟨_, inter_mem U.2 V.2⟩, inter_subset_left, inter_subset_right⟩⟩⟩
  let l : Ultrafilter (𝓝 k).sets := Ultrafilter.of atBot
  obtain ⟨v, -, lim⟩ := isCompact_univ.ultrafilter_le_nhds (l.map p) (by simp)
  change Tendsto p (l : Filter _) (𝓝 v) at lim
  have conv {f : Ω → ℝ} (hf : Continuous f) :
      Tendsto (fun U => ∫ ω, f ω ∂(p U : Measure Ω)) (l : Filter _)
        (𝓝 (∫ ω, f ω ∂(v : Measure Ω))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim
      (ContinuousMap.equivBoundedOfCompact _ _ ⟨f, hf⟩)
  refine ⟨k, v, inferInstance, ge_of_tendsto' (conv hφ) (fun U => ?_), ?_⟩
  · apply le_of_mul_le_mul_left _ (pos U)
    rw [scale]
    exact keep U
  · intro f hf t V hV ht
    refine le_of_tendsto (conv hf) (Eventually.filter_mono (Ultrafilter.of_le atBot) ?_)
    refine (eventually_le_atBot (⟨V, hV⟩ : (𝓝 k).sets)).mono fun U hU => ?_
    apply le_of_mul_le_mul_left _ (pos U)
    rw [scale]
    exact ht _ ((sub U).trans hU) (compact U)

/-- From a positive continuous test, produce a fiber probability preserving positivity
and inheriting every continuous pairing constraint valid upon conditioning on any
compact subset of the base with positive mass. -/
theorem concentrate (hg : Continuous g) (hφ : Continuous φ)
    (h : 0 < ∫ ω, φ ω ∂m) :
    ∃ (k : K) (μ : Measure (g ⁻¹' {k})), IsProbabilityMeasure μ ∧
      (0 < ∫ ω : g ⁻¹' {k}, φ ω ∂μ) ∧
      ∀ f : Ω → ℝ, Continuous f → ∀ t : ℝ,
        (∀ s, IsCompact s → (∫ ω in g ⁻¹' s, f ω ∂m) ≤ m.real (g ⁻¹' s) * t) →
        (∫ ω : g ⁻¹' {k}, f ω ∂μ) ≤ t := by
  obtain ⟨c, hc, hc'⟩ := exists_between h
  obtain ⟨k, v, hv, good, transfer⟩ := concentrate_raw hg hφ hc'
  let := TopologicalSpace.metrizableSpaceMetric K
  have ae : ∀ᵐ ω ∂v, ω ∈ g ⁻¹' {k} := by
    let f ω := dist (g ω) k
    have hf : Continuous f := hg.dist continuous_const
    have int (w : Measure Ω) [IsFiniteMeasure w] : Integrable f w :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have nn : 0 ≤ f := fun _ => dist_nonneg
    suffices e : (∫ ω, f ω ∂v) ≤ 0 by
      refine ((integral_eq_zero_iff_of_nonneg nn (int v)).mp
        (e.antisymm (integral_nonneg nn))).mono fun ω e => dist_eq_zero.mp e
    apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    apply transfer f hf t _ (Metric.ball_mem_nhds k ht)
    intro s sub hs
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (int _) (integrable_const _) (hg.measurable hs.measurableSet)
      (fun _ hx => le_of_lt (sub hx))
  have emb := MeasurableEmbedding.subtype_coe (hg.measurable (measurableSet_singleton k))
  let μ := v.comap (Subtype.val : (g ⁻¹' {k}) → Ω)
  have eq : μ.map Subtype.val = v := by
    rw [emb.map_comap, Subtype.range_val]
    exact Measure.restrict_eq_self_of_ae_mem ae
  refine ⟨k, μ, ⟨?_⟩, ?_, ?_⟩
  · have e := Measure.map_apply (μ := μ) emb.measurable MeasurableSet.univ
    rw [eq, measure_univ] at e
    exact e.symm
  · rw [← emb.integral_map, eq]
    exact hc.trans_le good
  · intro f hf t ht
    rw [← emb.integral_map, eq]
    exact transfer f hf t _ univ_mem (fun s _ => ht s)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Beacon

/-!
## Conditioning into a common position

Lift tensor sums and point tests from the scalar subsystem to the horizontal M,
assuming cylinderability of thin scores and a fiber theorem. See the hypotheses
of `Pose.point`.
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open _root_.MeasureTheory Set Filter
open scoped Ac _root_.Topology

variable {K : Type} [Group K]

variable {W : Ac.{0}} [Tensor W] {C M H L : WireSys W} {X : W}
variable {Ω : Type} [TopologicalSpace Ω] {J : Joint H L Ω}
  {c : C.Emb M} {i : M.Emb H} {j : M.Emb L} {a : M.RightAct K} {g : Ω → K}
variable [H.Complete] {F : Score (H.pred X)} {t : ℝ}

def Cylinders (i : M.Emb H) : Prop :=
  ∀ ⦃X : W⦄ ⦃F : Score (H.pred X)⦄ ⦃t : ℝ⦄, F.Bounded → Thin i F t → Far i F t

theorem thin_twist (a : M.RightAct K) (k : K) :
    Thin (i.comp (a.act k)) F t ↔ Thin i F t := by
  constructor
  · intro h x
    simpa only [WireSys.Emb.comp_app, a.act_act_inv, WireSys.Emb.rk_app] using h (a.act k⁻¹ x)
  · intro h x
    simpa only [WireSys.Emb.comp_app, WireSys.Emb.rk_app] using h (a.act k x)

theorem Sums.twist [H.Independent] (h : Sums i) (a : M.RightAct K) (k : K) :
    Sums (i.comp (a.act k)) := by
  simpa only [Sums, thin_twist] using h

variable [TopologicalSpace K] [MeasurableSpace K] [IsTopologicalGroup K] [BorelSpace K]
  [SecondCountableTopology K] [CompactSpace K]

variable [T2Space K] [L.Complete] [L.Independent]
variable [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]
  {m : Measure Ω} [IsProbabilityMeasure m]

-- Any improvement can be witnessed in a fiber, where now the local tests work.
private theorem Pose.slice (p : Pose J c i j a g) (hm : J.Test (i.comp c) m)
    {φ : Ω → ℝ} (hc : Continuous φ) (h : 0 < ∫ ω, φ ω ∂m) :
    ∃ (k : K) (μ : Measure (g ⁻¹' {k})),
      IsProbabilityMeasure μ ∧ (0 < ∫ ω : g ⁻¹' {k}, φ ω ∂μ) ∧
      (J.pull (Subtype.val (p := (· ∈ (g ⁻¹' {k})))) continuous_subtype_val).Agree
        i (j.comp (a.act k⁻¹)) ∧
      ∀ ⦃X : W⦄ ⦃F : Score (H.pred X)⦄ ⦃t : ℝ⦄, F.Bounded → J.Local g m F t →
        ∀ y : L.pred X, ∫ ω : g ⁻¹' {k}, J.pair ω F (.ind y) ∂μ ≤ t * rk y := by
  obtain ⟨k, μ, b, r, d⟩ := Beacon.concentrate p.continuous hc h
  refine ⟨k, μ, b, r, ?_, ?_⟩
  · intro ω X x
    have eq : g ω = k := ω.property
    have e := p.shift_inv ω x
    rw [eq] at e
    exact e
  · intro X F t hF hl y
    apply d _ (J.continuous_pair hF.l2 (Score.bounded_ind _).l2)
    intro s hs
    rw [(p.haar hm).measureReal_preimage hs.measurableSet.nullMeasurableSet, ← mul_assoc]
    exact hl hs y

variable [H.Independent]

theorem Pose.sums (p : Pose J c i j a g) (hm : J.Test (i.comp c) m)
    (add : Sums (i.comp c)) (cyl : Cylinders i) : Sums i := by
  obtain ⟨k, μ, b, -, ag, d⟩ := p.slice hm (φ := fun _ => 1) continuous_const (by simp)
  intro X X' F F' t t' hF hF' h h' x
  specialize d (hF.tensor (H.pair X X') hF')
    (p.local_tensor hm add hF hF' (cyl hF h) (cyl hF' h')) ((j.comp (a.act k⁻¹)) x)
  simp_rw [← J.pair_pull Subtype.val continuous_subtype_val, ag.pair_ind_right] at d
  simpa only [integral_const, probReal_univ, one_smul, WireSys.Emb.rk_app] using d

omit [T2Space Ω] in
private theorem pos_support {φ : Ω → ℝ} (hc : Continuous φ) (h : 0 < ∫ ω, φ ω ∂m) :
    ∃ ω ∈ m.support, 0 < φ ω := by
  by_contra! bad
  obtain ⟨r, hr, h⟩ := exists_between h
  have low : {ω | r ≤ φ ω}ᶜ ∈ ae m := by
    apply (isClosed_le continuous_const hc).isCompact.compl_mem_sets_of_nhdsWithin
    intro ω hω
    have : ω ∉ m.support := fun he => hr.not_ge (le_trans hω (bad ω he))
    obtain ⟨t, ht, hm⟩ := Measure.notMem_support_iff_exists.mp this
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, compl_mem_ae_iff.mpr hm⟩
  refine h.not_ge ?_
  have hi := hc.integrable_of_hasCompactSupport (μ := m) (HasCompactSupport.of_compactSpace _)
  simpa using integral_mono_ae hi (integrable_const r)
    (mem_of_superset low fun _ hω => le_of_not_ge hω)

/-- The still-needed theorem when horizontal positions are aligned. -/
def Static (i : M.Emb H) (L : WireSys W) [L.Complete] [L.Independent] : Prop :=
  ∀ ⦃Ω : Type⦄ [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    ⦃J : Joint H L Ω⦄ ⦃j : M.Emb L⦄ ⦃μ : Measure Ω⦄ [IsProbabilityMeasure μ],
    J.Agree i j → J.Test i μ → Sums i → Sums j →
    ∀ ω ∈ μ.support, J.Test i (Measure.dirac ω)

theorem Pose.point (p : Pose J c i j a g) (hm : J.Test (i.comp c) m)
    (hi : Sums i) (hj : Sums j) (cyl : Cylinders i) (stat : Static i L)
    {ω : Ω} (hω : ω ∈ m.support) : J.Test i (Measure.dirac ω) := by
  intro X F t hF h y
  rw [integral_dirac]
  by_contra! bad
  let φ w := max 0 (J.pair w F (.ind y) - t * rk y)
  have hc : Continuous φ :=
    continuous_const.max ((J.continuous_pair hF.l2 (Score.bounded_ind _).l2).sub continuous_const)
  have pos : 0 < ∫ w, φ w ∂m := by
    rw [integral_pos_iff_support_of_nonneg (f := φ) (fun _ => le_max_left ..)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact (Measure.mem_support_iff_forall _).mp hω _ (hc.isOpen_support.mem_nhds
      ((sub_pos.mpr bad).trans_le (le_max_right ..)).ne')
  obtain ⟨k, μ, b, r, ag, d⟩ := p.slice hm hc pos
  have : CompactSpace (g ⁻¹' {k}) := isCompact_iff_compactSpace.mp
    (isClosed_singleton.preimage p.continuous).isCompact
  obtain ⟨z, hz, ph⟩ := pos_support (hc.comp continuous_subtype_val) r
  have good := stat ag (fun _ _ _ hb thin => d hb (p.local_far hm hb (cyl hb thin))) hi
    (hj.twist a _) z hz hF h y
  rw [integral_dirac, Joint.pair_pull] at good
  exact ph.not_ge (max_le le_rfl (sub_nonpos.mpr good))

end OAI.ArithmeticGeometry.Langlands.Viaduct
