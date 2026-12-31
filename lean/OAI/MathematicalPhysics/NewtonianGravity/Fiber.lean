module

public import OAI.MathematicalPhysics.NewtonianGravity.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Conditional volume on regular fibers

We prove existence and uniqueness of a measure with the defining coordinate
property. We use the change of variables theorem to glue the local constructions
on a countable cover.

* `exists_fiberChart`: submersion theorem in chart form.
* `isFiberVol` and `IsFiberVol.eq`: the defining property (as in Paper I §1.1)
  is satisfied uniquely by `fiberVol`.
* `fiberVol_pos`, `fiberVol_lt_top`: positivity and local finiteness.
* `piecewiseCarries_coordinates`, `volume_image_coordinates`: Jacobian formula for
  general coordinates on the fiber.

The proof is organized around this last formula (`CoordRule`). Any measure
given by the expected density in a chart satisfies the coordinate rule on
that chart by a triangular Jacobian calculation. Since this works for ANY
coordinate map, the rule can be glued over a countable measurable partition.
Conversely, by applying the rule to the coordinate maps of charts we obtain
the required property in all charts.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter MeasureTheory
open scoped Topology ENNReal FastNormed FastProdVol

open Module

/-! ## Measure preliminaries: two pasting principles, and densities -/

section

variable {α ι : Type*} [MeasurableSpace α] [Countable ι]
  {μ ν : Measure α} {s t : Set α} {p : ι → Set α}

/-- Disjoint refinement of a countable measurable cover (same index type). -/
theorem exists_disjoint_cover (h : ∀ i, MeasurableSet (p i)) :
    ∃ q : ι → Set α, (⋃ i, q i) = (⋃ i, p i) ∧
      Pairwise (fun i j => Disjoint (q i) (q j)) ∧
      (∀ i, MeasurableSet (q i)) ∧ ∀ i, q i ⊆ p i := by
  refine ⟨fun i => p i \ ⋃ j, ⋃ (_ : WellOrderingRel j i), p j, ?_, ?_, ?_, fun _ => sdiff_subset⟩
  · refine Subset.antisymm (iUnion_mono fun _ => sdiff_subset) ?_
    intro x hx
    have hw : WellFounded (WellOrderingRel (α := ι)) := WellOrderingRel.isWellOrder.wf
    have hn : {i | x ∈ p i}.Nonempty := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨hw.min _ hn, hw.min_mem _ hn, fun hx' => ?_⟩
    obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp hx'
    exact hw.not_lt_min {i | x ∈ p i} hjx hj
  · intro i j hij
    refine disjoint_left.mpr fun x hi hj => ?_
    rcases trichotomous (r := WellOrderingRel) i j with h | h | h
    · exact hj.2 (mem_iUnion₂.mpr ⟨i, h, hi.1⟩)
    · exact hij h
    · exact hi.2 (mem_iUnion₂.mpr ⟨j, h, hj.1⟩)
  · exact fun i => (h i).diff (.iUnion fun _ => .iUnion fun _ => h _)

private theorem paste_measures (hd : Pairwise (fun i j => Disjoint (p i) (p j)))
    (hp : ∀ i, MeasurableSet (p i)) (m : ι → Measure α) :
    ∃ μ : Measure α, (∀ᵐ x ∂μ, x ∈ ⋃ i, p i) ∧ ∀ i, μ.restrict (p i) = (m i).restrict (p i) := by
  refine ⟨Measure.sum (fun i => (m i).restrict (p i)), Measure.ae_sum_iff.mpr (fun i =>
    (ae_restrict_mem (hp i)).mono fun _ hx => mem_iUnion.mpr ⟨i, hx⟩), fun i => ?_⟩
  rw [Measure.restrict_sum _ (hp i)]
  ext s hs
  rw [Measure.sum_apply _ hs, tsum_eq_single i]
  · rw [Measure.restrict_restrict_of_subset Subset.rfl]
  · intro j hj
    rw [Measure.restrict_restrict (hp i), disjoint_iff_inter_eq_empty.mp (hd hj.symm),
      Measure.restrict_empty, Measure.coe_zero, Pi.zero_apply]

theorem restrict_eq_of_subset (h : μ.restrict t = ν.restrict t) (hs : s ⊆ t) :
    μ.restrict s = ν.restrict s := by
  rw [← Measure.restrict_restrict_of_subset hs, h, Measure.restrict_restrict_of_subset hs]

/-- Local uniqueness for measures carried by a set. -/
theorem measure_eq_of_restrict_local [TopologicalSpace α] [SecondCountableTopology α]
    (hμ : ∀ᵐ x ∂μ, x ∈ s) (hν : ∀ᵐ x ∂ν, x ∈ s)
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, MeasurableSet (s ∩ t) ∧ μ.restrict (s ∩ t) = ν.restrict (s ∩ t)) :
    μ = ν := by
  obtain ⟨C, hC, p, hp, hp'⟩ := cover_of_local
    (P := fun u => MeasurableSet u ∧ μ.restrict u = ν.restrict u) h
  have := hC.to_subtype
  obtain ⟨q, hq, hd, hm, hs⟩ := exists_disjoint_cover (fun i => (hp' i).1)
  rw [← Measure.restrict_eq_self_of_ae_mem hμ, ← Measure.restrict_eq_self_of_ae_mem hν,
    ← hp, ← hq, Measure.restrict_iUnion hd hm, Measure.restrict_iUnion hd hm]
  exact congrArg Measure.sum (funext fun i => restrict_eq_of_subset (hp' i).2 (hs i))

theorem withDensity_ofReal_lt_top_of_continuousOn {α : Type*} [TopologicalSpace α]
    [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {s : Set α} {w : α → ℝ} {μ : Measure α}
    (hs : IsCompact s) (hw : ContinuousOn w s) (hμ : μ s < ∞) :
    μ.withDensity (fun x => ENNReal.ofReal (w x)) s < ∞ := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hw
  rw [withDensity_apply _ hs.measurableSet]
  calc
    _ ≤ ∫⁻ _x in s, ENNReal.ofReal C ∂μ :=
      setLIntegral_mono measurable_const fun x hx =>
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x hx))
    _ < ∞ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ

theorem Carries.map {β : Type*} [MeasurableSpace β] [StandardBorelSpace α]
    [StandardBorelSpace β] {g : α → β}
    (μ : Measure α) (hs : MeasurableSet s) (hg : Measurable (s.domRestrict g)) (hi : InjOn g s) :
    Carries μ ((μ.restrict s).map g) g s := by
  have := hs.standardBorel
  have he := hg.measurableEmbedding (injOn_iff_injective.mp hi)
  refine .of_map_restrict hs he (Measure.restrict_eq_self_of_ae_mem ?_).symm
  have hm : MeasurableSet (g '' s) := range_domRestrict g s ▸ he.measurableSet_range
  exact (ae_map_iff (aemeasurable_restrict_of_measurable_subtype hs hg) hm).mpr
    ((ae_restrict_mem hs).mono fun _ => mem_image_of_mem _)

theorem Carries.withDensity_cancel {β : Type*} [MeasurableSpace β] {g : α → β}
    {ν : Measure β} {f : α → ℝ≥0∞} {f' : β → ℝ≥0∞}
    (h : Carries (μ.withDensity f) ν g s) (hf : Measurable (s.domRestrict f))
    (he : ∀ x ∈ s, f x * f' (g x) = 1) :
    Carries μ (ν.withDensity f') g s := by
  have hfin (x) (hx : x ∈ s) : f x < ∞ := by
    have := he x hx
    by_contra! hx'
    rw [top_le_iff.mp hx'] at this
    by_cases hz : f' (g x) = 0
    · exact zero_ne_one (by rwa [hz, mul_zero] at this)
    rw [ENNReal.top_mul hz] at this
    exact ENNReal.top_ne_one this
  have := h.withDensity_mul (r := 1) hf hfin he
  rwa [withDensity_one] at this

end

section

/-! ## Differential preliminaries -/

section

variable {E B Y : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace Y]

/-- Free coordinates of a chart. -/
abbrev fiberCoord (e : OpenPartialHomeomorph (B × Y) E) (x : E) : Y :=
  (e.symm x).2

/-- Parametrization on a fiber. -/
abbrev fiberParam (e : OpenPartialHomeomorph (B × Y) E) (b : B) (y : Y) : E :=
  e (b, y)

/-- Domain of a parametrization on a fiber. -/
abbrev fiberSource (e : OpenPartialHomeomorph (B × Y) E) (b : B) : Set Y :=
  {y | (b, y) ∈ e.source}

theorem isOpen_fiberSource (e : OpenPartialHomeomorph (B × Y) E) (b : B) :
    IsOpen (fiberSource e b) :=
  e.open_source.preimage (continuous_const.prodMk continuous_id')

theorem leftInvOn_fiberParam (e : OpenPartialHomeomorph (B × Y) E) (b : B) :
    LeftInvOn (fiberCoord e) (fiberParam e b) (fiberSource e b) :=
  fun _ h => congrArg Prod.snd (e.left_inv h)

end

section Calculus

variable {E B Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : E → B} {x : E}

theorem regularSet_of_eventuallyEq {g : E → B} (h : f =ᶠ[𝓝 x] g)
    (hx : x ∈ regularSet g) : x ∈ regularSet f :=
  ⟨hx.1.congr_of_eventuallyEq h, h.fderiv_eq (𝕜 := ℝ) ▸ hx.2⟩

theorem regularSet_comp {g : B → Y} (hg : f x ∈ regularSet g) (hf : x ∈ regularSet f) :
    x ∈ regularSet (g ∘ f) := by
  refine ⟨hg.1.comp x hf.1, ?_⟩
  rw [fderiv_comp x (hg.1.differentiableAt one_ne_zero) (hf.1.differentiableAt one_ne_zero)]
  exact hg.2.comp hf.2

theorem regularSet_of_linear {L : E →L[ℝ] B} (h : Function.Surjective L) :
    x ∈ regularSet L :=
  ⟨L.contDiff.contDiffAt, by rwa [L.fderiv]⟩

theorem regularSet_fst {x : E × B} : x ∈ regularSet Prod.fst :=
  regularSet_of_linear (L := ContinuousLinearMap.fst ℝ E B) (fun a => ⟨(a, 0), rfl⟩)

theorem regularSet_snd {x : E × B} : x ∈ regularSet Prod.snd :=
  regularSet_of_linear (L := ContinuousLinearMap.snd ℝ E B) (fun b => ⟨(0, b), rfl⟩)

private theorem fderiv_symm_comp {e : OpenPartialHomeomorph E B} (hx : x ∈ e.source)
    (hf : ContDiffAt ℝ 1 e x) (hg : ContDiffAt ℝ 1 e.symm (e x)) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ E := by
  have h : e.symm ∘ e =ᶠ[𝓝 x] id :=
    (e.open_source.eventually_mem hx).mono fun _ => e.left_inv
  rw [← fderiv_comp x (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero),
    h.fderiv_eq, fderiv_id]

private theorem bijective_fderiv {e : OpenPartialHomeomorph E B} (hx : x ∈ e.source)
    (hf : ContDiffAt ℝ 1 e x) (hg : ContDiffAt ℝ 1 e.symm (e x)) :
    Function.Bijective (fderiv ℝ e x) := by
  have hl : Function.LeftInverse (fderiv ℝ e.symm (e x)) (fderiv ℝ e x) :=
    fun v => DFunLike.congr_fun (fderiv_symm_comp hx hf hg) v
  have h' := fderiv_symm_comp (e := e.symm) (e.map_source hx) hg
  rw [e.left_inv hx] at h'
  have hr : Function.RightInverse (fderiv ℝ e.symm (e x)) (fderiv ℝ e x) :=
    fun v => DFunLike.congr_fun (h' hf) v
  exact ⟨hl.injective, hr.surjective⟩

namespace IsFiberChart

variable {e : OpenPartialHomeomorph (B × Y) E} {z : B × Y}
  (he : IsFiberChart f e)
include he

theorem contDiffAt (hz : z ∈ e.source) : ContDiffAt ℝ 1 e z :=
  he.contDiffOn.contDiffAt (e.open_source.mem_nhds hz)

theorem contDiffAt_symm (hx : x ∈ e.target) : ContDiffAt ℝ 1 e.symm x :=
  he.contDiffOn_symm.contDiffAt (e.open_target.mem_nhds hx)

theorem contDiffAt_coord (hx : x ∈ e.target) : ContDiffAt ℝ 1 (fiberCoord e) x :=
  (he.contDiffAt_symm hx).snd

theorem contDiffAt_param {b : B} {y : Y} (hy : y ∈ fiberSource e b) :
    ContDiffAt ℝ 1 (fiberParam e b) y :=
  (he.contDiffAt hy).comp y (contDiffAt_const.prodMk contDiffAt_id)

theorem symm_fst (hx : x ∈ e.target) : (e.symm x).1 = f x := by
  rw [← he.eq_fst _ (e.map_target hx), e.right_inv hx]

theorem prod_coord (hx : x ∈ e.target) : (f x, fiberCoord e x) = e.symm x :=
  Prod.ext (he.symm_fst hx).symm rfl

theorem bijective (hz : z ∈ e.source) : Function.Bijective (fderiv ℝ e z) :=
  bijective_fderiv hz (he.contDiffAt hz) (he.contDiffAt_symm (e.map_source hz))

theorem regularSet_symm (hx : x ∈ e.target) : x ∈ regularSet e.symm :=
  ⟨he.contDiffAt_symm hx, (bijective_fderiv (e := e.symm) hx
    (he.contDiffAt_symm hx) (he.contDiffAt (e.map_target hx))).2⟩

end IsFiberChart

end Calculus

variable {E B Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {f : E → B} {b : B} {x : E}
  {e : OpenPartialHomeomorph (B × Y) E}

-- Keep full finite dimensional assumptions for uniform API.
set_option linter.unusedSectionVars false in
theorem IsFiberChart.target_subset (he : IsFiberChart f e) :
    e.target ⊆ regularSet f := by
  intro x hx
  refine regularSet_of_eventuallyEq ?_ (regularSet_comp regularSet_fst (he.regularSet_symm hx))
  exact (e.open_target.eventually_mem hx).mono fun _ hy => (he.symm_fst hy).symm

theorem IsFiberChart.image (he : IsFiberChart f e) (b : B) :
    (fun y => e (b, y)) '' {y | (b, y) ∈ e.source} = e.target ∩ regFiber f b := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    have hx := e.map_source hy
    exact ⟨hx, he.target_subset hx, he.eq_fst _ hy⟩
  · rintro x ⟨hx, _, rfl⟩
    refine ⟨fiberCoord e x, ?_, ?_⟩
    · change (f x, fiberCoord e x) ∈ e.source
      rw [he.prod_coord hx]
      exact e.map_target hx
    · change e (f x, fiberCoord e x) = _
      rw [he.prod_coord hx, e.right_inv hx]

-- Keep full finite dimensional assumptions for uniform API.
set_option linter.unusedSectionVars false in
theorem IsFiberChart.finrank_eq (he : IsFiberChart f e) {z : B × Y} (hz : z ∈ e.source) :
    finrank ℝ E = finrank ℝ B + finrank ℝ Y := by
  rw [← finrank_prod]
  exact (clEquivOfBijective _ (he.bijective hz)).symm.finrank_eq

theorem IsFiberChart.leftInvOn_coord (he : IsFiberChart f e) (b : B) :
    LeftInvOn (fiberParam e b) (fiberCoord e) (e.target ∩ regFiber f b) := by
  rw [← he.image]
  exact (leftInvOn_fiberParam e b).rightInvOn_image

theorem IsFiberChart.image_coord (he : IsFiberChart f e) (b : B) :
    fiberCoord e '' (e.target ∩ regFiber f b) = fiberSource e b := by
  rw [← he.image]
  exact (leftInvOn_fiberParam e b).image_image

theorem IsFiberChart.mapsTo_coord (he : IsFiberChart f e) (b : B) :
    MapsTo (fiberCoord e) (e.target ∩ regFiber f b) (fiberSource e b) :=
  mapsTo_iff_image_subset.mpr (he.image_coord b).subset

/-! ## The submersion theorem for our charts -/

theorem exists_linear_fiberCoord (hd : finrank ℝ Y = finrank ℝ E - finrank ℝ B)
    (L : E →L[ℝ] B) (h : Function.Surjective L) :
    ∃ M : E →L[ℝ] Y, Function.Bijective (L.prod M) := by
  let K := L.toLinearMap.ker
  have hdK : finrank ℝ B + finrank ℝ K = finrank ℝ E := by
    have := L.toLinearMap.finrank_range_add_finrank_ker
    rwa [LinearMap.range_eq_top.mpr h, finrank_top] at this
  let e := LinearEquiv.ofFinrankEq K Y (show finrank ℝ K = finrank ℝ Y by omega)
  obtain ⟨M, hM⟩ := e.toLinearMap.exists_extend
  have he (x : K) : M x = e x := DFunLike.congr_fun hM x
  have hi : Function.Injective (L.toLinearMap.prod M) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    let z : K := ⟨x, congrArg Prod.fst hx⟩
    have hz : z = 0 := by
      apply e.injective
      rw [map_zero, ← he]
      exact congrArg Prod.snd hx
    exact congrArg Subtype.val hz
  have hd' : finrank ℝ E = finrank ℝ (B × Y) := by rw [finrank_prod]; omega
  exact ⟨M.toContinuousLinearMap, hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd').mp hi⟩

omit [FiniteDimensional ℝ B] in
theorem exists_diffeomorph_C1 (hf : ContDiffAt ℝ 1 f x)
    (h : Function.Bijective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph E B, ⇑e = f ∧ x ∈ e.source ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target := by
  have hf' : HasFDerivAt f (clEquivOfBijective _ h : E →L[ℝ] B) x :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph f hf' one_ne_zero
  have hi : ContDiffAt ℝ 1 e.symm (e x) := hf.to_localInverse hf' one_ne_zero
  let s := {y | ContDiffAt ℝ 1 f y ∧ ContDiffAt ℝ 1 e.symm (e y)}
  have hs : x ∈ interior s :=
    mem_interior_iff_mem_nhds.mpr ((hf.eventually (by decide)).and
      (hf.continuousAt.eventually (hi.eventually (by decide))))
  refine ⟨e.restr s, rfl, ⟨hf.mem_toOpenPartialHomeomorph_source hf' one_ne_zero, hs⟩,
    fun y hy => ?_, fun z hz => ?_⟩
  · exact (show y ∈ s from interior_subset hy.2).1.contDiffWithinAt
  · have hz' := (show e.symm z ∈ s from interior_subset hz.2).2
    rw [e.right_inv hz.1] at hz'
    exact hz'.contDiffWithinAt

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ Y] in
theorem exists_fiberChart_of_bijective {g : E → Y} (hf : ContDiffAt ℝ 1 f x)
    (hg : ContDiffAt ℝ 1 g x)
    (h : Function.Bijective ((fderiv ℝ f x).prod (fderiv ℝ g x))) :
    ∃ e : OpenPartialHomeomorph (B × Y) E,
      IsFiberChart f e ∧ x ∈ e.target ∧ ⇑e.symm = fun y => (f y, g y) := by
  have hd := (hf.differentiableAt one_ne_zero).hasFDerivAt.prodMk
    (hg.differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨e, he, hx, hec, hei⟩ := exists_diffeomorph_C1 (hf.prodMk hg) (by rwa [hd.fderiv])
  refine ⟨e.symm, ⟨hei, hec, ?_⟩, hx, he⟩
  intro z hz
  have := e.right_inv hz
  rw [he] at this
  exact congrArg Prod.fst this

theorem exists_fiberChart_of_finrank (hx : x ∈ regularSet f)
    (hd : finrank ℝ Y = finrank ℝ E - finrank ℝ B) :
    ∃ e : OpenPartialHomeomorph (B × Y) E, IsFiberChart f e ∧ x ∈ e.target := by
  obtain ⟨M, hM⟩ := exists_linear_fiberCoord hd _ hx.2
  obtain ⟨e, he, hxe, -⟩ :=
    exists_fiberChart_of_bijective hx.1 M.contDiff.contDiffAt (by rwa [M.fderiv])
  exact ⟨e, he, hxe⟩

theorem exists_fiberChart (hx : x ∈ regularSet f) :
    ∃ e : OpenPartialHomeomorph (B × (Fin (finrank ℝ E - finrank ℝ B) → ℝ)) E,
      IsFiberChart f e ∧ x ∈ e.target :=
  exists_fiberChart_of_finrank hx (by rw [finrank_pi, Fintype.card_fin])

theorem isOpen_regularSet (f : E → B) : IsOpen (regularSet f) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨e, he, hxe⟩ := exists_fiberChart hx
  exact mem_of_superset (e.open_target.mem_nhds hxe) he.target_subset

theorem measurableSet_regFiber [MeasurableSpace E] [BorelSpace E] (f : E → B) (b : B) :
    MeasurableSet (regFiber f b) := by
  borelize B
  have hc : ContinuousOn f (regularSet f) := fun _ hx => hx.1.continuousAt.continuousWithinAt
  exact (measurable_restrict_iff (isOpen_regularSet f).measurableSet).mp
    hc.domRestrict.measurable (measurableSet_singleton b)

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureSpace B] [BorelSpace B] [Measure.IsAddHaarMeasure (volume : Measure B)]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-! ## Jacobians in a chart -/

/-- The (nonnegative extended real) Jacobian density of a function. -/
abbrev jacDensity (f : E → B) (x : E) : ℝ≥0∞ :=
  ENNReal.ofReal (jac (fderiv ℝ f x))

theorem measurable_jac_fderiv (f : E → B) :
    Measurable (fun x => jac (fderiv ℝ f x)) :=
  continuous_jac.measurable.comp (measurable_fderiv ℝ f)

theorem measurable_jacDensity (f : E → B) : Measurable (jacDensity f) :=
  (measurable_jac_fderiv f).ennreal_ofReal

theorem jac_fderiv_comp {g : B → Y} (hd : finrank ℝ E = finrank ℝ B)
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    jac (fderiv ℝ (g ∘ f) x) = jac (fderiv ℝ g (f x)) * jac (fderiv ℝ f x) := by
  rw [fderiv_comp x hg hf]
  exact jac_comp hd _ _

theorem jac_fderiv_fst_prod {g : E × Y → B} {z : E × Y} (hg : DifferentiableAt ℝ g z) :
    jac (fderiv ℝ (fun z => (z.1, g z)) z) = jac (fderiv ℝ (fun y => g (z.1, y)) z.2) := by
  have h := hg.hasFDerivAt.comp (f := fun y => (z.1, y)) z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  rw [(hasFDerivAt_fst.prodMk hg.hasFDerivAt).fderiv]
  change _ = jac (fderiv ℝ (g ∘ fun y => (z.1, y)) z.2)
  rw [h.fderiv]
  refine Eq.trans (jac_lower_triangular rfl _ (ContinuousLinearMap.id ℝ E)
    ((fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ E Y)) (fun _ => rfl) (fun _ => rfl)) ?_
  rw [jac_id, one_mul]

theorem IsFiberChart.jac_pos (he : IsFiberChart f e) {z : B × Y} (hz : z ∈ e.source) :
    0 < jac (fderiv ℝ e z) :=
  OAI.MathematicalPhysics.NewtonianGravity.jac_pos.mpr (he.bijective hz)

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasureSpace Z]
  [FiniteDimensional ℝ Z] [BorelSpace Z] [Measure.IsAddHaarMeasure (volume : Measure Z)]

/-- The coordinate change formula behind conditioning: in chart variables,
`(f,g)` becomes `(b,g∘e)`, so we have a triangular Jacobian. -/
theorem IsFiberChart.jac_slice (he : IsFiberChart f e) {g : E → Z} {y : Y}
    (hy : y ∈ fiberSource e b) (hg : DifferentiableAt ℝ g (e (b, y))) :
    jac (fderiv ℝ e (b, y)) * jac (fderiv ℝ (fun x => (f x, g x)) (e (b, y))) =
      jac (fderiv ℝ (g ∘ fiberParam e b) y) := by
  have he' := (he.contDiffAt hy).differentiableAt one_ne_zero
  have hf := (he.target_subset (e.map_source hy)).1.differentiableAt one_ne_zero
  have h : (fun x => (f x, g x)) ∘ e =ᶠ[𝓝 (b, y)] (fun z => (z.1, (g ∘ e) z)) :=
    (e.open_source.eventually_mem hy).mono fun _ hz => Prod.ext (he.eq_fst _ hz) rfl
  have hd := jac_finrank (he.jac_pos hy)
  rw [mul_comm, ← jac_fderiv_comp hd (hf.prodMk hg) he', h.fderiv_eq]
  exact jac_fderiv_fst_prod (hg.comp _ he')

theorem IsFiberChart.jac_coord_mul (he : IsFiberChart f e) (hx : x ∈ e.target ∩ regFiber f b) :
    jac (fderiv ℝ (fun z => (f z, fiberCoord e z)) x) *
      jac (fderiv ℝ e (b, fiberCoord e x)) = 1 := by
  rw [← he.image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hc := (he.contDiffAt_coord (e.map_source hy)).differentiableAt one_ne_zero
  have h : fiberCoord e ∘ fiberParam e b =ᶠ[𝓝 y] id :=
    ((isOpen_fiberSource e b).eventually_mem hy).mono fun _ hy => leftInvOn_fiberParam _ _ hy
  have hi : fiberCoord e (e (b, y)) = y := h.eq_of_nhds
  rw [hi, mul_comm, he.jac_slice hy hc, h.fderiv_eq, fderiv_id, jac_id]

/-! ## Construction -/

/-- Desired local property of the conditional measure: coordinate formula in the
direction TO coordinates; `g` needn't actually be a chart (we get an area formula). -/
private def CoordRule (f : E → B) (μ : Measure E) (u : Set E) : Prop :=
  ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasureSpace Z]
    [FiniteDimensional ℝ Z] [BorelSpace Z] [Measure.IsAddHaarMeasure (volume : Measure Z)]
    {g : E → Z} {s : Set E},
    finrank ℝ E ≤ finrank ℝ B + finrank ℝ Z →
    MeasurableSet s → s ⊆ u → (∀ x ∈ s, ContDiffAt ℝ 1 g x) →
      PiecewiseCarries (μ.withDensity (jacDensity (fun x => (f x, g x)))) volume g s

private theorem coordRule_of_param (he : IsFiberChart f e) {μ : Measure E}
    (hc : Carries (volume.withDensity (fun y => jacDensity e (b, y))) μ
      (fiberParam e b) (fiberSource e b)) :
    CoordRule f μ (e.target ∩ regFiber f b) := by
  intro Z _ _ _ _ _ _ g s hd hs hse hg
  -- Work on the inverse image t of s in the chart.
  let t := fiberSource e b ∩ fiberParam e b ⁻¹' s
  have ht : MeasurableSet t := hc.measurableSet_preimage hs
  have ht' : fiberParam e b '' t = s := by
    rw [← he.image] at hse
    exact (image_inter_preimage _ _ _).trans (inter_eq_self_of_subset_right hse)
  rw [← ht']
  rcases t.eq_empty_or_nonempty with ht0 | ⟨y, hy⟩
  · rw [ht0, image_empty]
    exact Carries.empty.piecewiseCarries
  -- Weight the passage by the Jacobian for (f,g). The source density
  -- becomes the Jacobian of g ∘ fiberParam.
  have hc' : Carries (volume.withDensity (jacDensity (g ∘ fiberParam e b)))
      (μ.withDensity (jacDensity (fun x => (f x, g x)))) (fiberParam e b) t := by
    refine (hc.mono ht inter_subset_left).withDensity_mul ?_
      (fun _ _ => ENNReal.ofReal_lt_top) ?_
    · exact (measurable_jacDensity e).comp (measurable_const.prodMk measurable_subtype_coe)
    · intro y hy
      exact (ENNReal.ofReal_mul (jac_nonneg _)).symm.trans (congrArg ENNReal.ofReal
        (he.jac_slice hy.1 ((hg _ hy.2).differentiableAt one_ne_zero)))
  -- Now simply apply change of variables.
  have hd' : finrank ℝ Y ≤ finrank ℝ Z :=
    Nat.le_of_add_le_add_left ((he.finrank_eq hy.1).symm.le.trans hd)
  have ha := piecewiseCarries_of_contDiffAt hd' ht
    (g := g ∘ fiberParam e b) (fun y hy => (hg _ hy.2).comp y (he.contDiffAt_param hy.1))
  have hl : LeftInvOn (fiberCoord e) (fiberParam e b) t :=
    fun _ hy => leftInvOn_fiberParam _ _ hy.1
  refine (ha.comp (hc'.symm hl).piecewiseCarries ?_).congr ?_
  · exact mapsTo_iff_image_subset.mpr hl.image_image.subset
  · exact fun _ hx => congrArg g (hl.rightInvOn_image hx)

private theorem exists_coordRule_patch (he : IsFiberChart f e) (b : B) :
    ∃ μ, CoordRule f μ (e.target ∩ regFiber f b) := by
  have hc : ContinuousOn (fiberParam e b) (fiberSource e b) :=
    fun _ hy => (he.contDiffAt_param hy).continuousAt.continuousWithinAt
  exact ⟨_, coordRule_of_param he (.map _ (isOpen_fiberSource e b).measurableSet
    hc.domRestrict.measurable (leftInvOn_fiberParam _ _).injOn)⟩

/-- Paste the local measures. We needn't prove any agreement on overlaps:
the rule on any disjoint refinement suffices to establish the rule for the sum. -/
private theorem exists_coordRule (f : E → B) (b : B) :
    ∃ μ, (∀ᵐ x ∂μ, x ∈ regFiber f b) ∧ CoordRule f μ (regFiber f b) := by
  obtain ⟨C, hC, p, hp, h⟩ := cover_of_local (s := regFiber f b)
    (P := fun u => MeasurableSet u ∧ ∃ μ, CoordRule f μ u)
    (by
      intro x hx
      obtain ⟨e, he, hxe⟩ := exists_fiberChart hx.1
      exact ⟨_, e.open_target.mem_nhds hxe,
        (measurableSet_regFiber _ _).inter e.open_target.measurableSet,
        by rw [inter_comm]; exact exists_coordRule_patch he b⟩)
  have := hC.to_subtype
  obtain ⟨q, hq, hd, hm, hqp⟩ := exists_disjoint_cover (fun i => (h i).1)
  choose m hm' using fun i => (h i).2
  obtain ⟨μ, hae, hμ⟩ := paste_measures hd hm m
  rw [← hp, ← hq]
  refine ⟨μ, hae, ?_⟩
  intro Z _ _ _ _ _ _ g s hdim hs hsub hg
  rw [← inter_eq_self_of_subset_left hsub, inter_iUnion]
  refine .iUnion fun i => ?_
  have hi := hs.inter (hm i)
  refine (hm' i hdim hi (inter_subset_right.trans (hqp i)) (fun x hx => hg x hx.1)).congr_source ?_
  rw [restrict_withDensity hi, restrict_withDensity hi,
    restrict_eq_of_subset (hμ i) inter_subset_right]

private theorem isFiberVol_of_coordRule {μ : Measure E}
    (hμ : ∀ᵐ x ∂μ, x ∈ regFiber f b) (h : CoordRule f μ (regFiber f b)) :
    IsFiberVol f b μ where
  ae_mem := hμ
  chart := by
    intro Y _ _ _ _ _ _ e he
    rcases (fiberSource e b).eq_empty_or_nonempty with hem | ⟨y, hy⟩
    · change Carries _ _ _ (fiberSource e b)
      rw [hem]
      exact .empty
    have hl := he.leftInvOn_coord b
    have hc := (h (he.finrank_eq hy).le
      (e.open_target.measurableSet.inter (measurableSet_regFiber f b)) inter_subset_right
      (fun _ hx => he.contDiffAt_coord hx.1)).carries hl.injOn
    have hc' : Carries μ (volume.withDensity (fun y => jacDensity e (b, y)))
        (fiberCoord e) (e.target ∩ regFiber f b) := by
      refine hc.withDensity_cancel ((measurable_jacDensity _).comp measurable_subtype_coe)
        (fun x hx => ?_)
      unfold jacDensity
      rw [← ENNReal.ofReal_mul (jac_nonneg _), he.jac_coord_mul hx, ENNReal.ofReal_one]
    have := hc'.symm hl
    rw [he.image_coord] at this
    exact this

/-! ## The conditional volume -/

theorem isFiberVol (f : E → B) (b : B) : IsFiberVol f b (fiberVol f b) := by
  obtain ⟨μ, hμ, h⟩ := exists_coordRule f b
  exact isFiberVol_of_exists ⟨μ, isFiberVol_of_coordRule hμ h⟩

theorem IsFiberVol.eq {μ : Measure E} (h : IsFiberVol f b μ) :
    μ = fiberVol f b := by
  refine measure_eq_of_restrict_local h.ae_mem (isFiberVol f b).ae_mem fun x hx => ?_
  obtain ⟨e, he, hxe⟩ := exists_fiberChart hx.1
  refine ⟨_, e.open_target.mem_nhds hxe,
    (measurableSet_regFiber _ _).inter e.open_target.measurableSet, ?_⟩
  rw [inter_comm, ← he.image]
  exact (h.chart he).map_restrict.symm.trans ((isFiberVol f b).chart he).map_restrict

theorem ae_mem_regFiber (f : E → B) (b : B) :
    ∀ᵐ x ∂fiberVol f b, x ∈ regFiber f b :=
  (isFiberVol f b).ae_mem

@[simp] theorem fiberVol_restrict_regFiber (f : E → B) (b : B) :
    (fiberVol f b).restrict (regFiber f b) = fiberVol f b :=
  Measure.restrict_eq_self_of_ae_mem (ae_mem_regFiber f b)

theorem IsFiberChart.carries (he : IsFiberChart f e) (b : B) :
    Carries (volume.withDensity fun y => ENNReal.ofReal (jac (fderiv ℝ e (b, y))))
      (fiberVol f b) (fun y => e (b, y)) {y | (b, y) ∈ e.source} :=
  (isFiberVol f b).chart he

theorem IsFiberChart.restrict_target (he : IsFiberChart f e) (b : B) :
    (fiberVol f b).restrict e.target =
      ((volume.restrict {y | (b, y) ∈ e.source}).withDensity
        (fun y => ENNReal.ofReal (jac (fderiv ℝ e (b, y))))).map (fun y => e (b, y)) := by
  have h := (he.carries b).map_restrict
  rw [restrict_withDensity (he.carries b).measurableSet, he.image,
    ← Measure.restrict_restrict e.open_target.measurableSet, fiberVol_restrict_regFiber] at h
  exact h.symm

theorem IsFiberChart.image_null_iff (he : IsFiberChart f e) {s : Set Y}
    (hs : s ⊆ {y | (b, y) ∈ e.source}) :
    fiberVol f b ((fun y => e (b, y)) '' s) = 0 ↔ volume s = 0 := by
  have hm : Measurable (fun y => jacDensity e (b, y)) :=
    (measurable_jacDensity e).comp (measurable_const.prodMk measurable_id)
  rw [(he.carries b).measure_image_of_subset hs,
    withDensity_apply_eq_zero hm, inter_eq_self_of_subset_right]
  exact fun _ hy => (ENNReal.ofReal_pos.mpr (he.jac_pos (hs hy))).ne'

theorem fiberVol_pos (hx : x ∈ regFiber f b) {s : Set E} (hs : s ∈ 𝓝 x) :
    0 < fiberVol f b s := by
  obtain ⟨e, he, hxe⟩ := exists_fiberChart hx.1
  have hmem : x ∈ e.target ∩ regFiber f b := ⟨hxe, hx⟩
  rw [← he.image] at hmem
  obtain ⟨y, hy, rfl⟩ := hmem
  have hn : fiberSource e b ∩ fiberParam e b ⁻¹' s ∈ 𝓝 y :=
    inter_mem ((isOpen_fiberSource e b).mem_nhds hy) ((he.contDiffAt_param hy).continuousAt hs)
  have hm : fiberParam e b '' _ ⊆ s := image_subset_iff.mpr
    (inter_subset_right (s := fiberSource e b))
  refine lt_of_lt_of_le (pos_iff_ne_zero.mpr ?_) (measure_mono hm)
  exact (he.image_null_iff inter_subset_left).not.mpr (volume.measure_pos_of_mem_nhds hn).ne'

theorem fiberVol_finiteAt (b : B) (hx : x ∈ regularSet f) :
    ∃ t ∈ 𝓝 x, fiberVol f b t < ∞ := by
  have hc : fiberVol f b (regFiber f b)ᶜ = 0 := ae_mem_regFiber f b
  by_cases h : f x = b
  swap
  · exact ⟨(regFiber f b)ᶜ, mem_of_superset (hx.1.continuousAt.eventually_ne h)
      (fun _ h' hx => h' hx.2),
      hc.trans_lt ENNReal.zero_lt_top⟩
  obtain ⟨e, he, hxe⟩ := exists_fiberChart hx
  obtain ⟨K, hK, hi, hsub⟩ := exists_compact_subset (isOpen_fiberSource e b)
    (he.mapsTo_coord b ⟨hxe, hx, h⟩)
  let t := e.target ∩ fiberCoord e ⁻¹' K
  refine ⟨t, inter_mem (e.open_target.mem_nhds hxe)
    ((he.contDiffAt_coord hxe).continuousAt (mem_interior_iff_mem_nhds.mp hi)), ?_⟩
  have ht : t ∩ regFiber f b ⊆ fiberParam e b '' K :=
    fun _ hz => ⟨_, hz.1.2, he.leftInvOn_coord b ⟨hz.1.1, hz.2⟩⟩
  rw [← measure_inter_conull hc]
  refine lt_of_le_of_lt (measure_mono ht) ?_
  rw [(he.carries b).measure_image_of_subset hsub]
  exact withDensity_ofReal_lt_top_of_continuousOn hK
    ((continuousOn_jac (fun _ => he.contDiffAt)).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => hsub hy))
    hK.measure_lt_top

theorem fiberVol_lt_top (b : B) {s : Set E} (hs : IsCompact s)
    (hs' : s ⊆ regularSet f) :
    fiberVol f b s < ∞ := by
  refine hs.induction_on (p := fun s => fiberVol f b s < ∞) ?_
    (fun _ _ ht => lt_of_le_of_lt (measure_mono ht))
    (fun _ _ => measure_union_lt_top) ?_
  · rw [measure_empty]
    exact ENNReal.zero_lt_top
  · intro x hx
    obtain ⟨t, ht, h⟩ := fiberVol_finiteAt b (hs' hx)
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, h⟩

instance fiberVol_sigmaFinite (f : E → B) (b : B) : SigmaFinite (fiberVol f b) := by
  obtain ⟨C, hC, p, hp, h⟩ := cover_of_local (s := regFiber f b)
    (P := fun s => fiberVol f b s < ∞) (by
      intro x hx
      obtain ⟨t, ht, h⟩ := fiberVol_finiteAt b hx.1
      exact ⟨t, ht, lt_of_le_of_lt (measure_mono inter_subset_right) h⟩)
  have := hC.to_subtype
  refine Measure.sigmaFinite_of_countable ((countable_range p).insert (regFiber f b)ᶜ) ?_ ?_
  · rintro s (rfl | ⟨i, rfl⟩)
    · exact lt_of_eq_of_lt (ae_mem_regFiber f b) ENNReal.zero_lt_top
    · exact h i
  · rw [sUnion_insert, sUnion_range, hp, compl_union_self]

end

/-! ## Coordinate rule -/

variable {E B F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasureSpace B]
  [FiniteDimensional ℝ B] [BorelSpace B] [Measure.IsAddHaarMeasure (volume : Measure B)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F]
  [FiniteDimensional ℝ F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
  {f : E → B} {b : B} {s : Set E} {g : E → F}

/-- Using coordinates along the fiber turns the weighted conditional volume into volume.
When coordinates fail at some points (`jac = 0`) their contribution is zero.
-/
theorem piecewiseCarries_coordinates
    (hd : finrank ℝ E ≤ finrank ℝ B + finrank ℝ F)
    (hs : MeasurableSet s) (hf : s ⊆ regFiber f b) (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g x) :
    PiecewiseCarries ((fiberVol f b).withDensity
      (fun x => ENNReal.ofReal (jac (fderiv ℝ (fun y => (f y, g y)) x)))) volume g s := by
  obtain ⟨μ, hμ, h⟩ := exists_coordRule f b
  rw [← (isFiberVol_of_coordRule hμ h).eq]
  exact h hd hs hf hg

theorem volume_image_coordinates
    (hd : finrank ℝ E ≤ finrank ℝ B + finrank ℝ F)
    (hs : MeasurableSet s) (hf : s ⊆ regFiber f b) (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g x)
    (hi : InjOn g s) :
    volume (g '' s) =
      ∫⁻ x in s, ENNReal.ofReal (jac (fderiv ℝ (fun y => (f y, g y)) x)) ∂fiberVol f b := by
  rw [((piecewiseCarries_coordinates hd hs hf hg).carries hi).measure_image, withDensity_apply _ hs]

end OAI.MathematicalPhysics.NewtonianGravity
