module

public import OAI.MathematicalPhysics.NewtonianGravity.FiberMap
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Disintegration and slab estimates

Iterated conditioning on the regular locus. Importantly this works for every conditioning
value at the outer level. No smoothness hypotheses are needed: by definition the measures
live on the regular points.

The lower semicontinuity results permit passing from volume bounds in slabs to upper bounds
on a particular fiber. The estimates apply to lower semicontinuous nonnegative weights
or open sets.

* `measurable_lintegral_fiberVol`, `lowerSemicontinuous_lintegral_fiberVol`
* `lintegral_fiberVol`, `lintegral_fiberVol_comp`, `lintegral_fiberVol_prod`
* `fiberVol_preimage_null`, `ae_fiberVol_deriv_eq_zero`
* `fiberVol_le_of_slab`, `fiberVol_prod_le_of_slab`

To disintegrate volume conditioned on `g ∘ f` in two stages, we go to an `f`-chart,
where the conditioned volume factors (up to Jacobian density) into the conditioned
volume for `g` on the base and ordinary volume on the free coordinates. We can
sum chart-wise identities by a partition of unity. The same device works for lower
semicontinuity, which holds chart-wise by Fatou.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter MeasureTheory
open scoped Topology ENNReal FastNormed FastProdVol

/-! ## Lower semicontinuity helpers -/

section

variable {α β : Type*} [TopologicalSpace α] {u v : α → ℝ≥0∞} {s : Set α}

theorem lscAt_mul {x : α} (hu : LowerSemicontinuousAt u x) (hv : LowerSemicontinuousAt v x) :
    LowerSemicontinuousAt (fun x => u x * v x) x :=
  lowerSemicontinuousAt_iff_le_liminf.mpr
    ((mul_le_mul' hu.le_liminf hv.le_liminf).trans ENNReal.le_liminf_mul)

theorem lsc_mul (hu : LowerSemicontinuous u) (hv : LowerSemicontinuous v) :
    LowerSemicontinuous (fun x => u x * v x) :=
  fun x => lscAt_mul (hu x) (hv x)

theorem lsc_of_open (hs : IsOpen s) (hu : LowerSemicontinuousOn u s)
    (h : EqOn v u s) (h₀ : ∀ x ∉ s, v x = 0) :
    LowerSemicontinuous v := by
  intro x
  refine lowerSemicontinuousAt_iff.mpr fun a ha => ?_
  by_cases hx : x ∈ s
  · rw [h hx] at ha
    have he := lowerSemicontinuousWithinAt_iff.mp (hu x hx) a ha
    rw [hs.nhdsWithin_eq hx] at he
    exact ((hs.eventually_mem hx).and he).mono fun _ hy => (h hy.1).symm ▸ hy.2
  · rw [h₀ x hx] at ha
    exact (not_lt_of_ge zero_le ha).elim

theorem lsc_indicator (hs : IsOpen s) (hu : LowerSemicontinuousOn u s) :
    LowerSemicontinuous (s.indicator u) :=
  lsc_of_open hs hu (fun _ hx => indicator_of_mem hx _) (fun _ hx => indicator_of_notMem hx _)

theorem lsc_lintegral [FirstCountableTopology α]
    [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β] {μ : Measure β}
    {g : α × β → ℝ≥0∞} (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x => ∫⁻ y, g (x, y) ∂μ) := by
  intro x
  have hm (a : α) : Measurable (fun y => g (a, y)) :=
    (hg.comp (continuous_const.prodMk continuous_id)).measurable
  refine lowerSemicontinuousAt_iff_le_liminf.mpr
    (le_trans (lintegral_mono fun y => ?_) (lintegral_liminf_le hm))
  have hy : LowerSemicontinuousAt (fun a => g (a, y)) x :=
    hg.comp (continuous_id.prodMk continuous_const) x
  exact hy.le_liminf

end

variable {E B C : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasureSpace B]
  [FiniteDimensional ℝ B] [BorelSpace B] [Measure.IsAddHaarMeasure (volume : Measure B)]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [MeasureSpace C]
  [FiniteDimensional ℝ C] [BorelSpace C] [Measure.IsAddHaarMeasure (volume : Measure C)]

variable {s : Set E} {w : E → ℝ≥0∞}

/-! ## Localization by a partition of unity -/

private theorem exists_lsc_partition {X ι : Type*} [MetricSpace X]
    {s : Set X} {U : ι → Set X} (hs : IsOpen s) (hU : ∀ i, IsOpen (U i)) (h : s ⊆ ⋃ i, U i) :
    ∃ v : ι → X → ℝ≥0∞, (∀ i, LowerSemicontinuous (v i)) ∧
      (∀ i x, x ∉ U i → v i x = 0) ∧ ∀ x ∈ s, ∑' i, v i x = 1 := by
  classical
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i => (Subtype.val : s → X) ⁻¹' U i) (fun i => (hU i).preimage continuous_subtype_val)
    (fun x _ => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (h x.property)
      exact mem_iUnion.mpr ⟨i, hi⟩)
  let v (i : ι) (x : X) := if hx : x ∈ s then ENNReal.ofReal (p i ⟨x, hx⟩) else 0
  have hv (i) (x : s) : v i x = ENNReal.ofReal (p i x) := dite_eq_left x.property
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i
    have hc : ContinuousOn (v i) s :=
      continuousOn_iff_continuous_domRestrict.mpr
        ((ENNReal.continuous_ofReal.comp (p i).continuous).congr (fun x => (hv i x).symm))
    exact lsc_of_open hs hc.lowerSemicontinuousOn (fun _ _ => rfl) (fun _ hx => dite_eq_right hx)
  · intro i x hx
    by_cases hxs : x ∈ s
    · have he : p i ⟨x, hxs⟩ = 0 :=
        not_ne_iff.mp fun hne => hx (hp i (subset_closure hne))
      unfold v
      rw [dite_eq_left hxs, he, ENNReal.ofReal_zero]
    · exact dite_eq_right hxs
  · intro x hx
    let y : s := ⟨x, hx⟩
    change ∑' i, v i y = 1
    simp only [hv]
    rw [tsum_eq_sum (s := p.finsupport y),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.nonneg i y),
      p.sum_finsupport (mem_univ y), ENNReal.ofReal_one]
    intro i hi
    have he : p i y = 0 := not_ne_iff.mp fun hne => hi ((p.mem_finsupport y).mpr hne)
    rw [he, ENNReal.ofReal_zero]

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [MeasureSpace B] [BorelSpace B] [Measure.IsAddHaarMeasure (volume : Measure B)] in
private theorem exists_fiber_partition (f : E → B) :
    ∃ (I : Set E) (_ : I.Countable) (v : I → E → ℝ≥0∞)
      (e : I → OpenPartialHomeomorph
        (B × (Fin (Module.finrank ℝ E - Module.finrank ℝ B) → ℝ)) E),
      (∀ i, LowerSemicontinuous (v i)) ∧ (∀ i, IsFiberChart f (e i)) ∧
      (∀ i x, x ∉ (e i).target → v i x = 0) ∧ ∀ x ∈ regularSet f, ∑' i, v i x = 1 := by
  let Y := Fin (Module.finrank ℝ E - Module.finrank ℝ B) → ℝ
  obtain ⟨I, hI, t, ht, h⟩ := cover_of_local (s := regularSet f)
    (P := fun u => ∃ e : OpenPartialHomeomorph (B × Y) E, IsFiberChart f e ∧ u ⊆ e.target)
    (fun x hx => by
      obtain ⟨e, he, hxe⟩ := exists_fiberChart hx
      exact ⟨_, e.open_target.mem_nhds hxe, e, he, inter_subset_right⟩)
  choose e he hte using h
  obtain ⟨v, hv, hv₀, hv₁⟩ := exists_lsc_partition (isOpen_regularSet f)
    (fun i => (e i).open_target) (ht.symm.subset.trans (iUnion_mono hte))
  exact ⟨I, hI, v, e, hv, he, hv₀, hv₁⟩

private theorem lintegral_partition {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [Countable ι] {s : Set X} {t : ι → Set X}
    {v : ι → X → ℝ≥0∞} {μ : Measure X} {w : X → ℝ≥0∞}
    (hv : ∀ i, LowerSemicontinuous (v i)) (hv₀ : ∀ i x, x ∉ t i → v i x = 0)
    (h : ∀ x ∈ s, ∑' i, v i x = 1) (ht : ∀ i, t i ⊆ s) (hs : MeasurableSet s)
    (hw : Measurable w) :
    ∫⁻ x in s, w x ∂μ = ∑' i, ∫⁻ x in t i, v i x * w x ∂μ := by
  calc
    _ = ∫⁻ x in s, ∑' i, v i x * w x ∂μ :=
      lintegral_congr_ae ((ae_restrict_mem hs).mono fun x hx => by
        dsimp; rw [ENNReal.tsum_mul_right, h x hx, one_mul])
    _ = ∑' i, ∫⁻ x in s, v i x * w x ∂μ :=
      lintegral_tsum fun i => ((hv i).measurable.mul hw).aemeasurable
    _ = _ := by
      refine tsum_congr fun i => ?_
      rw [← Measure.restrict_restrict_of_subset (ht i)]
      refine (setLIntegral_eq_of_support_subset ?_).symm
      intro x hx
      exact of_not_not fun hxt => hx (by dsimp; rw [hv₀ i x hxt, zero_mul])

theorem measurable_indicator_of_restrict {X Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Z] [Zero Z] {s : Set X} {w : X → Z}
    (hs : MeasurableSet s) (h : Measurable (s.domRestrict w)) :
    Measurable (s.indicator w) := by
  intro t ht
  rw [indicator_preimage, Set.ite, inter_comm]
  exact ((measurable_restrict_iff hs).mp h ht).union ((measurable_const ht).diff hs)

theorem Carries.lintegral_withDensity {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {s : Set X} {j : X → ℝ≥0∞} {g : X → Z} {μ : Measure X} {ν : Measure Z}
    (h : Carries (μ.withDensity j) ν g s) (hj : Measurable j) (hj' : ∀ x, j x < ∞)
    (w : Z → ℝ≥0∞) :
    ∫⁻ z in g '' s, w z ∂ν = ∫⁻ x, s.indicator (fun x => j x * w (g x)) x ∂μ := by
  rw [h.lintegral_image, lintegral_indicator h.measurableSet,
    restrict_withDensity h.measurableSet]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ hj (.of_forall hj') _

/-! ## Local formulas
The same weight in chart coordinates is used on a fiber (fixed base point)
or for a composite constraint (integrated also in the base point).
-/

variable {Y : Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasureSpace Y]
  [FiniteDimensional ℝ Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

section

variable {f : E → B} {e : OpenPartialHomeomorph (B × Y) E}

private def weight (e : OpenPartialHomeomorph (B × Y) E) (w : E → ℝ≥0∞) : B × Y → ℝ≥0∞ :=
  e.source.indicator (fun z => jacDensity e z * w (e z))

private theorem measurable_weight (e : OpenPartialHomeomorph (B × Y) E)
    (hw : Measurable w) : Measurable (weight e w) :=
  measurable_indicator_of_restrict e.open_source.measurableSet
    (((measurable_jacDensity _).comp measurable_subtype_coe).mul
      (hw.comp e.continuousOn.domRestrict.measurable))

private theorem lsc_weight (he : IsFiberChart f e) (hw : LowerSemicontinuous w) :
    LowerSemicontinuous (weight e w) := by
  refine lsc_indicator e.open_source (fun z hz => ?_)
  have hj := (continuousOn_jac (fun _ => he.contDiffAt)).continuousAt
    (e.open_source.mem_nhds hz)
  exact (lscAt_mul (ENNReal.continuous_ofReal.continuousAt.comp hj).lowerSemicontinuousAt
    (LowerSemicontinuousAt.comp (hw _) (he.contDiffAt hz).continuousAt)
    ).lowerSemicontinuousWithinAt _

private theorem IsFiberChart.integral_weight (he : IsFiberChart f e) (b : B) (w : E → ℝ≥0∞) :
    ∫⁻ x in e.target, w x ∂fiberVol f b = ∫⁻ y, weight e w (b, y) := by
  have h := (he.carries b).lintegral_withDensity
    ((measurable_jacDensity _).comp (measurable_const.prodMk measurable_id))
    (fun _ => ENNReal.ofReal_lt_top) w
  rw [he.image, ← Measure.restrict_restrict e.open_target.measurableSet,
    fiberVol_restrict_regFiber] at h
  exact h.trans (lintegral_congr (fun y =>
    indicator_comp_right (s := e.source) (g := fun z => jacDensity e z * w (e z)) (x := y)
      (Prod.mk b)))

theorem carries_fiberVol_constraint_eq {g : Y → E} {f' : Y → B} {t : Set Y}
    (ht : IsOpen t) (hg : ContDiffOn ℝ 1 g t) (hi : InjOn g t)
    (hd : ∀ x ∈ t, 0 < jac (fderiv ℝ g x))
    (h : ∀ x ∈ t, f (g x) = f' x) (b : B) :
    Carries ((fiberVol f' b).withDensity (jacDensity g)) (fiberVol f b) g t := by
  have ha : 0 < jac (ContinuousLinearMap.id ℝ B) := by rw [jac_id]; exact one_pos
  have hc := carries_fiberVol (f' := f) (f := f') (b := b) (c := b) ht hg hi hd ha
    (fun x hx => by rw [h x hx]; rfl)
  simpa only [jac_id, div_one] using hc

private theorem IsFiberChart.integral_weight_comp (he : IsFiberChart f e) (g : B → C) (c : C)
    (w : E → ℝ≥0∞) :
    ∫⁻ x in e.target, w x ∂fiberVol (g ∘ f) c =
      ∫⁻ z, weight e w z ∂(fiberVol g c).prod volume := by
  have hc := carries_fiberVol_constraint_eq (f := g ∘ f) (f' := fun z => g z.1)
    e.open_source he.contDiffOn e.injOn (fun _ => he.jac_pos)
    (fun z hz => congrArg g (he.eq_fst _ hz)) c
  rw [fiberVol_comp_fst] at hc
  rw [← e.image_source_eq_target]
  exact hc.lintegral_withDensity (measurable_jacDensity _) (fun _ => ENNReal.ofReal_lt_top) w

end

theorem fiberVol_restrict_regularSet (f : E → B) (b : B) :
    (fiberVol f b).restrict (regularSet f) = fiberVol f b :=
  Measure.restrict_eq_self_of_ae_mem ((ae_mem_regFiber f b).mono fun _ hx => hx.1)

private theorem fiber_integral_formula {ι : Type*} [Countable ι] {f : E → B}
    {v : ι → E → ℝ≥0∞} {e : ι → OpenPartialHomeomorph (B × Y) E}
    (hv : ∀ i, LowerSemicontinuous (v i)) (he : ∀ i, IsFiberChart f (e i))
    (hv₀ : ∀ i x, x ∉ (e i).target → v i x = 0) (hv₁ : ∀ x ∈ regularSet f, ∑' i, v i x = 1)
    (hw : Measurable w) (b : B) :
    ∫⁻ x, w x ∂fiberVol f b = ∑' i, ∫⁻ y, weight (e i) (fun x => v i x * w x) (b, y) := by
  rw [← fiberVol_restrict_regularSet, lintegral_partition (t := fun i => (e i).target)
    hv hv₀ hv₁ (fun i => (he i).target_subset) (isOpen_regularSet f).measurableSet hw]
  exact tsum_congr fun i => (he i).integral_weight b _

/-! ## Measurability and lower semicontinuity -/

theorem measurable_lintegral_fiberVol' (f : E → B) (hw : Measurable w) :
    Measurable (fun b => ∫⁻ x, w x ∂fiberVol f b) := by
  obtain ⟨I, hI, v, e, hv, he, hv₀, hv₁⟩ := exists_fiber_partition f
  have := hI.to_subtype
  rw [funext (fiber_integral_formula hv he hv₀ hv₁ hw)]
  exact Measurable.tsum fun i =>
    (measurable_weight (e i) ((hv i).measurable.mul hw)).lintegral_prod_right'

theorem measurable_lintegral_fiberVol (f : E → B) {w : B → E → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) :
    Measurable (fun b => ∫⁻ x, w b x ∂fiberVol f b) := by
  let w' := (regularSet f).indicator (fun x => w (f x) x)
  have hm : Measurable w' := by
    refine measurable_indicator_of_restrict (isOpen_regularSet f).measurableSet ?_
    have hc : ContinuousOn f (regularSet f) :=
      fun _ hx => hx.1.continuousAt.continuousWithinAt
    exact hw.comp (hc.domRestrict.measurable.prodMk measurable_subtype_coe)
  have he (b) : ∫⁻ x, w' x ∂fiberVol f b = ∫⁻ x, w b x ∂fiberVol f b :=
    lintegral_congr_ae ((ae_mem_regFiber f b).mono fun x hx => by
      dsimp [w']; rw [indicator_of_mem hx.1, hx.2])
  rw [← funext he]
  exact measurable_lintegral_fiberVol' f hm

theorem measurable_fiberVol_apply (f : E → B) (hs : MeasurableSet s) :
    Measurable (fun b => fiberVol f b s) := by
  simpa only [lintegral_indicator_one hs] using
    measurable_lintegral_fiberVol' f (w := s.indicator 1) (measurable_const.indicator hs)

theorem lowerSemicontinuous_lintegral_fiberVol (f : E → B)
    (hw : LowerSemicontinuous w) :
    LowerSemicontinuous (fun b => ∫⁻ x, w x ∂fiberVol f b) := by
  obtain ⟨I, hI, v, e, hv, he, hv₀, hv₁⟩ := exists_fiber_partition f
  have := hI.to_subtype
  rw [funext (fiber_integral_formula hv he hv₀ hv₁ hw.measurable)]
  exact lowerSemicontinuous_tsum fun i => lsc_lintegral (lsc_weight (he i) (lsc_mul (hv i) hw))

theorem lowerSemicontinuous_fiberVol_apply (f : E → B) (hs : IsOpen s) :
    LowerSemicontinuous (fun b => fiberVol f b s) := by
  simpa only [lintegral_indicator_one hs.measurableSet] using
    lowerSemicontinuous_lintegral_fiberVol f (w := s.indicator 1)
      (lsc_indicator hs (lowerSemicontinuous_const.lowerSemicontinuousOn _))

/-! ## Disintegration -/

/-- Condition in two stages. We recover the conditional volume for the composite,
restricted to where the inner constraint map is regular. -/
theorem lintegral_fiberVol_comp (f : E → B) (g : B → C) (c : C)
    (hw : Measurable w) :
    ∫⁻ b, (∫⁻ x, w x ∂fiberVol f b) ∂fiberVol g c =
      ∫⁻ x in regularSet f, w x ∂fiberVol (g ∘ f) c := by
  obtain ⟨I, hI, v, e, hv, he, hv₀, hv₁⟩ := exists_fiber_partition f
  have := hI.to_subtype
  have hm (i) : Measurable (weight (e i) (fun x => v i x * w x)) :=
    measurable_weight (e i) ((hv i).measurable.mul hw)
  rw [funext (fiber_integral_formula hv he hv₀ hv₁ hw),
    lintegral_tsum (fun i => (hm i).lintegral_prod_right'.aemeasurable),
    lintegral_partition hv hv₀ hv₁ (fun i => (he i).target_subset)
      (isOpen_regularSet f).measurableSet hw]
  refine tsum_congr fun i => ?_
  rw [(he i).integral_weight_comp, lintegral_prod _ (hm i).aemeasurable]

theorem lintegral_fiberVol_comp_apply (f : E → B) (g : B → C) (c : C)
    (hs : MeasurableSet s) :
    ∫⁻ b, fiberVol f b s ∂fiberVol g c =
      fiberVol (g ∘ f) c (s ∩ regularSet f) := by
  simpa only [lintegral_indicator_one hs, Measure.restrict_apply hs] using
    lintegral_fiberVol_comp (w := s.indicator 1) f g c (measurable_const.indicator hs)

theorem lintegral_fiberVol (f : E → B) (hw : Measurable w) :
    ∫⁻ b, (∫⁻ x, w x ∂fiberVol f b) =
      ∫⁻ x in regularSet f, w x := by
  simpa only [fiberVol_zeroDim] using lintegral_fiberVol_comp f (fun _ => (0 : Fin 0 → ℝ)) 0 hw

theorem lintegral_fiberVol_apply (f : E → B) (hs : MeasurableSet s) :
    ∫⁻ b, fiberVol f b s = volume (s ∩ regularSet f) := by
  simpa only [lintegral_indicator_one hs, Measure.restrict_apply hs] using
    lintegral_fiberVol (w := s.indicator 1) f (measurable_const.indicator hs)

theorem fiberVol_swap (f : E → B) (g : E → C) (b : B) (c : C) :
    fiberVol (fun x => (f x, g x)) (b, c) = fiberVol (fun x => (g x, f x)) (c, b) :=
  fiberVol_linear jac_prodComm (fun _ => rfl) rfl

theorem lintegral_fiberVol_prod (f : E → B) (g : E → C) (b : B) (hw : Measurable w) :
    ∫⁻ c, (∫⁻ x, w x ∂fiberVol (fun x => (f x, g x)) (b, c)) =
      ∫⁻ x in regularSet (fun x => (f x, g x)), w x ∂fiberVol f b := by
  have hfst : fiberVol (Prod.fst : B × C → B) b = (Measure.dirac b).prod volume := by
    rw [← fiberVol_id]
    exact fiberVol_comp_fst id b
  have h := lintegral_fiberVol_comp (fun x => (f x, g x)) Prod.fst b hw
  rw [hfst, lintegral_prod _ (measurable_lintegral_fiberVol' _ hw).aemeasurable,
    lintegral_dirac] at h
  exact h

theorem lintegral_fiberVol_prod_apply (f : E → B) (g : E → C) (b : B)
    (hs : MeasurableSet s) :
    ∫⁻ c, fiberVol (fun x => (f x, g x)) (b, c) s =
      fiberVol f b (s ∩ regularSet (fun x => (f x, g x))) := by
  simpa only [lintegral_indicator_one hs, Measure.restrict_apply hs] using
    lintegral_fiberVol_prod (w := s.indicator 1) f g b (measurable_const.indicator hs)

/-! ## Restricting disintegration -/

private theorem disintegrate_set {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} {k : Z → Measure X} {s : Set X}
    {w : X → ℝ≥0∞} {g : X → Z} {t : Set Z}
    (h : ∀ {v : X → ℝ≥0∞}, Measurable v →
      ∫⁻ z, ∫⁻ x, v x ∂k z ∂ν = ∫⁻ x in s, v x ∂μ)
    (hk : ∀ z, ∀ᵐ x ∂k z, x ∈ s ∧ g x = z)
    (hs : MeasurableSet s) (hg : Measurable (s.domRestrict g))
    (hw : Measurable w) (ht : MeasurableSet t) :
    ∫⁻ z in t, ∫⁻ x, w x ∂k z ∂ν = ∫⁻ x in g ⁻¹' t ∩ s, w x ∂μ := by
  have hm := (measurable_restrict_iff hs).mp hg ht
  have h' := h (hw.indicator hm)
  rw [lintegral_indicator hm, Measure.restrict_restrict_of_subset inter_subset_left] at h'
  rw [inter_comm, ← h', ← lintegral_indicator ht]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ t
  · rw [indicator_of_mem hz]
    exact lintegral_congr_ae ((hk z).mono fun x hx =>
      (indicator_of_mem (show x ∈ s ∩ g ⁻¹' t from ⟨hx.1, show g x ∈ t from hx.2 ▸ hz⟩) w).symm)
  · rw [indicator_of_notMem hz, ← lintegral_zero (μ := k z)]
    exact lintegral_congr_ae ((hk z).mono fun x hx =>
      (indicator_of_notMem (fun h => hz (hx.2 ▸ h.2)) w).symm)

theorem setLIntegral_fiberVol (f : E → B) (hw : Measurable w)
    {t : Set B} (ht : MeasurableSet t) :
    ∫⁻ b in t, ∫⁻ x, w x ∂fiberVol f b = ∫⁻ x in f ⁻¹' t ∩ regularSet f, w x := by
  have hc : ContinuousOn f (regularSet f) :=
    fun _ hx => hx.1.continuousAt.continuousWithinAt
  exact disintegrate_set (lintegral_fiberVol f) (ae_mem_regFiber f)
    (isOpen_regularSet f).measurableSet hc.domRestrict.measurable hw ht

theorem setLIntegral_fiberVol_prod (f : E → B) (g : E → C) (b : B) (hw : Measurable w)
    {t : Set C} (ht : MeasurableSet t) :
    ∫⁻ c in t, ∫⁻ x, w x ∂fiberVol (fun x => (f x, g x)) (b, c) =
      ∫⁻ x in g ⁻¹' t ∩ regularSet (fun x => (f x, g x)), w x ∂fiberVol f b := by
  have hc : ContinuousOn g (regularSet (fun x => (f x, g x))) :=
    fun _ hx => hx.1.snd.continuousAt.continuousWithinAt
  exact disintegrate_set (lintegral_fiberVol_prod f g b)
    (fun c => (ae_mem_regFiber _ (b, c)).mono fun _ hx => ⟨hx.1, congrArg Prod.snd hx.2⟩)
    (isOpen_regularSet _).measurableSet hc.domRestrict.measurable hw ht

theorem setLIntegral_fiberVol_apply (f : E → B) (hs : MeasurableSet s)
    {t : Set B} (ht : MeasurableSet t) :
    ∫⁻ b in t, fiberVol f b s = volume (s ∩ f ⁻¹' t ∩ regularSet f) := by
  simpa only [lintegral_indicator_one hs, Measure.restrict_apply hs, inter_assoc] using
    setLIntegral_fiberVol f (w := s.indicator 1) (measurable_const.indicator hs) ht

theorem setLIntegral_fiberVol_prod_apply (f : E → B) (g : E → C) (b : B)
    (hs : MeasurableSet s) {t : Set C} (ht : MeasurableSet t) :
    ∫⁻ c in t, fiberVol (fun x => (f x, g x)) (b, c) s =
      fiberVol f b (s ∩ g ⁻¹' t ∩ regularSet (fun x => (f x, g x))) := by
  simpa only [lintegral_indicator_one hs, Measure.restrict_apply hs, inter_assoc] using
    setLIntegral_fiberVol_prod f g b (w := s.indicator 1) (measurable_const.indicator hs) ht

theorem fiberVol_preimage_null (f : E → B) (g : E → C) (b : B) {t : Set C}
    (ht : volume t = 0) :
    fiberVol f b (g ⁻¹' t ∩ regularSet (fun x => (f x, g x))) = 0 := by
  obtain ⟨u, htu, hu, hμ⟩ := exists_measurable_superset_of_null ht
  refine measure_mono_null (inter_subset_inter_left _ (preimage_mono htu)) ?_
  have h := setLIntegral_fiberVol_prod_apply f g b MeasurableSet.univ hu
  rw [univ_inter, Measure.restrict_eq_zero.mpr hμ, lintegral_zero_measure] at h
  exact h.symm

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem regularSet_prod_scalar {X Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Z} {g : X → ℝ} {x v : X}
    (hx : x ∈ regularSet f) (hg : ContDiffAt ℝ 1 g x)
    (hv : fderiv ℝ f x v = 0) (h : fderiv ℝ g x v ≠ 0) :
    x ∈ regularSet (fun x => (f x, g x)) := by
  refine ⟨hx.1.prodMk hg, ?_⟩
  rw [((hx.1.differentiableAt one_ne_zero).hasFDerivAt.prodMk
    (hg.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
  intro z
  obtain ⟨w, hw⟩ := hx.2 z.1
  let t := (z.2 - fderiv ℝ g x w) / fderiv ℝ g x v
  refine ⟨w + t • v, Prod.ext ?_ ?_⟩
  · change fderiv ℝ f x (w + t • v) = _
    rw [map_add, map_smul, hv, smul_zero, add_zero, hw]
  · change fderiv ℝ g x (w + t • v) = _
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h, add_sub_cancel]

/-- A C¹ constraint that is constant on a set must be stationary
in tangent directions a.e. there: otherwise a component can be used for
further disintegration. -/
theorem ae_fiberVol_deriv_eq_zero (f : E → B) (b : B) (g : E → F) (c : F) :
    ∀ᵐ x ∂fiberVol f b, ContDiffAt ℝ 1 g x → g x = c →
      ∀ v, fderiv ℝ f x v = 0 → fderiv ℝ g x v = 0 := by
  let e := Module.finBasis ℝ F
  let L := fun i => (e.coord i).toContinuousLinearMap
  have h : ∀ᵐ x ∂fiberVol f b, ∀ i, x ∉ (L i ∘ g) ⁻¹' {L i c} ∩
      regularSet (fun y => (f y, (L i ∘ g) y)) :=
    ae_all_iff.mpr fun i => compl_mem_ae_iff.mpr (fiberVol_preimage_null f (L i ∘ g) b
      (Real.volume_singleton (a := L i c)))
  refine ((ae_mem_regFiber f b).and h).mono ?_
  rintro x ⟨hx, hi⟩ hg hc v hv
  refine e.ext_elem fun i => ?_
  change L i (fderiv ℝ g x v) = L i 0
  rw [map_zero]
  refine of_not_not fun hne => hi i ⟨congrArg (L i) hc,
    regularSet_prod_scalar hx.1 ((L i).contDiff.contDiffAt.comp _ hg) hv ?_⟩
  rw [((L i).hasFDerivAt.comp x (hg.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
  exact hne

end

variable {f : E → B} {b : B} {g : E → C} {c : C} {K : ℝ≥0∞}

/-! ## Slab bounds -/

/-- Testing on small balls suffices to bound a lower semicontinuous function. -/
theorem le_of_lsc_average {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasureSpace X] [OpensMeasurableSpace X]
    [Measure.IsOpenPosMeasure (volume : Measure X)]
    [IsLocallyFiniteMeasure (volume : Measure X)]
    {w : X → ℝ≥0∞} {x : X} (hw : LowerSemicontinuousAt w x)
    (h : ∃ᶠ r in 𝓝[>] (0 : ℝ),
      (∫⁻ y in Metric.ball x r, w y) ≤ K * volume (Metric.ball x r)) :
    w x ≤ K := by
  by_contra! hn
  obtain ⟨a, ha, ha'⟩ := exists_between hn
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (lowerSemicontinuousAt_iff.mp hw a ha')
  obtain ⟨r, hr, h₀, hrδ⟩ := (h.and_eventually (Ioc_mem_nhdsGT hδ)).exists
  have hle : a * volume (Metric.ball x r) ≤ K * volume (Metric.ball x r) := by
    rw [← setLIntegral_const]
    exact le_trans (setLIntegral_mono' measurableSet_ball (fun y hy =>
      le_of_lt (hs (Metric.ball_subset_ball hrδ hy)))) hr
  exact ha.not_ge ((ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos _ _ h₀).ne'
    measure_ball_lt_top.ne).mp hle)

theorem lintegral_fiberVol_le_of_slab (hw : LowerSemicontinuous w)
    (h : ∃ᶠ r in 𝓝[>] (0 : ℝ),
      (∫⁻ x in f ⁻¹' Metric.ball b r, w x) ≤ K * volume (Metric.ball b r)) :
    (∫⁻ x, w x ∂fiberVol f b) ≤ K := by
  refine le_of_lsc_average (x := b) (lowerSemicontinuous_lintegral_fiberVol f hw b) (h.mono ?_)
  intro r hr
  rw [setLIntegral_fiberVol f hw.measurable measurableSet_ball]
  exact (lintegral_mono_set inter_subset_left).trans hr

theorem fiberVol_le_of_slab (hs : IsOpen s)
    (h : ∃ᶠ r in 𝓝[>] (0 : ℝ),
      volume (s ∩ f ⁻¹' Metric.ball b r) ≤ K * volume (Metric.ball b r)) :
    fiberVol f b s ≤ K := by
  rw [← lintegral_indicator_one hs.measurableSet]
  refine lintegral_fiberVol_le_of_slab
    (lsc_indicator hs (lowerSemicontinuous_const.lowerSemicontinuousOn _)) (h.mono ?_)
  exact fun r hr => by
    rw [lintegral_indicator_one hs.measurableSet, Measure.restrict_apply hs.measurableSet]
    exact hr

theorem lintegral_fiberVol_prod_le_of_slab
    (hw : LowerSemicontinuousOn w (regularSet (fun x => (f x, g x))))
    (h : ∃ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ x in g ⁻¹' Metric.ball c r, w x ∂fiberVol f b)
      ≤ K * volume (Metric.ball c r)) :
    (∫⁻ x, w x ∂fiberVol (fun x => (f x, g x)) (b, c)) ≤ K := by
  let u := fun x => (f x, g x)
  have hopen := isOpen_regularSet u
  let v := (regularSet u).indicator w
  have hv : LowerSemicontinuous v := lsc_indicator hopen hw
  have hcont : LowerSemicontinuousAt (fun c => ∫⁻ x, v x ∂fiberVol u (b, c)) c :=
    (lowerSemicontinuous_lintegral_fiberVol u hv).comp
      (continuous_const.prodMk continuous_id) c
  change (∫⁻ x, w x ∂fiberVol u (b, c)) ≤ K
  rw [← fiberVol_restrict_regularSet, ← lintegral_indicator hopen.measurableSet]
  refine le_of_lsc_average (w := fun c => ∫⁻ x, v x ∂fiberVol u (b, c)) hcont (h.mono ?_)
  intro r hr
  rw [setLIntegral_fiberVol_prod f g b hv.measurable measurableSet_ball]
  calc
    _ ≤ ∫⁻ x in g ⁻¹' Metric.ball c r, v x ∂fiberVol f b :=
      lintegral_mono_set inter_subset_left
    _ ≤ _ := le_trans (lintegral_mono (indicator_le_self _ _)) hr

theorem fiberVol_prod_le_of_slab (hs : IsOpen s)
    (h : ∃ᶠ r in 𝓝[>] (0 : ℝ),
      fiberVol f b (s ∩ g ⁻¹' Metric.ball c r) ≤ K * volume (Metric.ball c r)) :
    fiberVol (fun x => (f x, g x)) (b, c) s ≤ K := by
  rw [← lintegral_indicator_one hs.measurableSet]
  have hw : LowerSemicontinuous (s.indicator (1 : E → ℝ≥0∞)) :=
    lsc_indicator hs (lowerSemicontinuous_const.lowerSemicontinuousOn _)
  refine lintegral_fiberVol_prod_le_of_slab (hw.lowerSemicontinuousOn _) (h.mono ?_)
  exact fun r hr => by
    rw [lintegral_indicator_one hs.measurableSet, Measure.restrict_apply hs.measurableSet]
    exact hr

end OAI.MathematicalPhysics.NewtonianGravity
