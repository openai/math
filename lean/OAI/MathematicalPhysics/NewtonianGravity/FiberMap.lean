module

public import OAI.MathematicalPhysics.NewtonianGravity.Fiber

/-!
# Changing variables on regular fibers

The Jacobian acting on conditional volume is the ambient Jacobian divided by
the Jacobian transverse to the fibers. We give an area-formula version; when
the map is one-to-one this directly gives a measure-preserving passage.

We also develop coordinate calculus: invariance, scaling, nullity, products and
solving a constraint for a variable.

* `piecewiseCarries_fiberVol`: general area formula. Proof: locally take the
  coordinates on the target as coordinates (possibly with degeneracies) on the
  source fiber and apply the coordinate rule. The Jacobian calculation happens
  by composing two ways through the pair of spaces (see `jac_transverse`).
* `carries_fiberVol`: for C¹ maps which transform constraints via an invertible
  affine transformation.
* `fiberVol_image_zero`: lower-dimensional images.
* `carries_fiberVol_graph`: solving for variables.
* `fiberVol_zeroDim`, `fiberVol_id`, `fiberVol_prodMap`: no constraints,
  full constraints and product rule.
* `carries_fiberVol_param`: general parametrization rule, used e.g. to
  prove the graph and product rules.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter MeasureTheory
open scoped Topology ENNReal FastNormed FastProdVol
open Module

/-! ## Regular points -/

section

variable {E B C F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → B} {b : B} {c : C} {x : E}

theorem regFiber_of_affine {g : E → C} {A : B →L[ℝ] C}
    (hf : x ∈ regFiber f b) (hA : Function.Surjective A)
    (h : ∀ᶠ y in 𝓝 x, g y - c = A (f y - b)) :
    x ∈ regFiber g c ∧ fderiv ℝ g x = A.comp (fderiv ℝ f x) := by
  have he : g =ᶠ[𝓝 x] (fun y => A (f y - b) + c) :=
    h.mono fun _ => sub_eq_iff_eq_add.mp
  have hd := hf.1.1.differentiableAt one_ne_zero
  have hd' : fderiv ℝ g x = A.comp (fderiv ℝ f x) :=
    (((A.hasFDerivAt.comp x (hd.hasFDerivAt.sub_const b)).add_const c).congr_of_eventuallyEq he).fderiv
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hd'⟩
  · exact ((A.contDiff.contDiffAt.comp x (hf.1.1.sub contDiffAt_const)).add
      contDiffAt_const).congr_of_eventuallyEq he
  · rw [hd']
    exact hA.comp hf.1.2
  · rw [he.eq_of_nhds, hf.2, sub_self, map_zero, zero_add]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ B]

theorem exists_fiber_section (hx : x ∈ regularSet f) :
    ∃ i : B → E, i (f x) = x ∧ ContDiffAt ℝ 1 i (f x) ∧ ∀ᶠ y in 𝓝 (f x), f (i y) = y := by
  obtain ⟨e, he, hx⟩ := exists_fiberChart hx
  let j := fun b : B => (b, fiberCoord e x)
  have hj : ContDiffAt ℝ 1 j (f x) := contDiffAt_id.prodMk contDiffAt_const
  have hjx : j (f x) = e.symm x := he.prod_coord hx
  have hs : j (f x) ∈ e.source := hjx.symm ▸ e.map_target hx
  refine ⟨e ∘ j, ?_, (he.contDiffAt hs).comp _ hj, ?_⟩
  · rw [Function.comp_apply, hjx, e.right_inv hx]
  · exact (hj.continuousAt.eventually (e.open_source.eventually_mem hs)).mono
      fun _ hy => he.eq_fst _ hy

/-- Cancellation by a submersion, with no assumed regularity of the outer function. -/
theorem regularSet_comp_iff (hx : x ∈ regularSet f) {g : B → C} :
    x ∈ regularSet (g ∘ f) ↔ f x ∈ regularSet g := by
  refine ⟨fun h => ?_, fun h => regularSet_comp h hx⟩
  obtain ⟨i, hix, hi, hi'⟩ := exists_fiber_section hx
  have hc : ContDiffAt ℝ 1 g (f x) := by
    have hi'' : ContDiffAt ℝ 1 (g ∘ f) (i (f x)) := by rw [hix]; exact h.1
    exact (hi''.comp (f x) hi).congr_of_eventuallyEq (hi'.mono fun _ hy => congrArg g hy.symm)
  have hs := h.2
  rw [fderiv_comp x (hc.differentiableAt one_ne_zero) (hx.1.differentiableAt one_ne_zero)] at hs
  exact ⟨hc, fun y => let ⟨v, hv⟩ := hs y; ⟨fderiv ℝ f x v, hv⟩⟩

theorem regFiber_comp_iff (hx : x ∈ regularSet f) {g : B → C} :
    x ∈ regFiber (g ∘ f) c ↔ f x ∈ regFiber g c :=
  and_congr (regularSet_comp_iff hx) Iff.rfl

omit [FiniteDimensional ℝ E] in
theorem regFiber_affine_iff {g : E → C} {A : B →L[ℝ] C}
    (hA : Function.Bijective A) (h : ∀ᶠ y in 𝓝 x, g y - c = A (f y - b)) :
    x ∈ regFiber g c ↔ x ∈ regFiber f b := by
  let L := clEquivOfBijective _ hA
  refine ⟨fun hx => ?_, fun hx => (regFiber_of_affine hx hA.2 h).1⟩
  exact (regFiber_of_affine (A := (L.symm : C →L[ℝ] B)) hx L.symm.surjective
    (h.mono fun y hy => by rw [hy]; exact (L.symm_apply_apply _).symm)).1

omit [FiniteDimensional ℝ B] in
theorem regularSet_prodMap [FiniteDimensional ℝ F] {g : F → C} {z : E × F} :
    z ∈ regularSet (Prod.map f g) ↔ z.1 ∈ regularSet f ∧ z.2 ∈ regularSet g := by
  constructor
  · intro hz
    have h₁ := regularSet_comp regularSet_fst hz
    have h₂ := regularSet_comp regularSet_snd hz
    exact ⟨(regularSet_comp_iff regularSet_fst).mp h₁, (regularSet_comp_iff regularSet_snd).mp h₂⟩
  · rintro ⟨hf, hg⟩
    refine ⟨hf.1.prodMap hg.1, ?_⟩
    rw [(HasFDerivAt.prodMap z (hf.1.differentiableAt one_ne_zero).hasFDerivAt
      (hg.1.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    intro y
    obtain ⟨v, hv⟩ := hf.2 y.1
    obtain ⟨w, hw⟩ := hg.2 y.2
    exact ⟨(v, w), Prod.ext hv hw⟩

omit [FiniteDimensional ℝ B] in
theorem regFiber_prodMap [FiniteDimensional ℝ F] (f : E → B) (g : F → C) (b : B) (c : C) :
    regFiber (Prod.map f g) (b, c) = regFiber f b ×ˢ regFiber g c := by
  ext z
  exact (and_congr regularSet_prodMap Prod.ext_iff).trans and_and_and_comm

end

variable {E B F C : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasureSpace B]
  [FiniteDimensional ℝ B] [BorelSpace B] [Measure.IsAddHaarMeasure (volume : Measure B)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F]
  [FiniteDimensional ℝ F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [MeasureSpace C]
  [FiniteDimensional ℝ C] [BorelSpace C] [Measure.IsAddHaarMeasure (volume : Measure C)]

variable {f : E → B} {b : B} {f' : F → C} {c : C} {s : Set E} {g : E → F}

/-! ## Change of variables between fibers -/

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasureSpace Y]
  [FiniteDimensional ℝ Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Chain rule in adapted coordinates. -/
theorem jac_transverse {p : F → Y} {x : E} {A : B →L[ℝ] C}
    (hd : finrank ℝ F = finrank ℝ C + finrank ℝ Y) (hd' : finrank ℝ B = finrank ℝ C)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hf' : DifferentiableAt ℝ f' (g x)) (hp : DifferentiableAt ℝ p (g x))
    (h : (fderiv ℝ f' (g x)).comp (fderiv ℝ g x) = A.comp (fderiv ℝ f x)) :
    jac A * jac (fderiv ℝ (fun x => (f x, p (g x))) x) =
      jac (fderiv ℝ (fun y => (f' y, p y)) (g x)) * jac (fderiv ℝ g x) := by
  let M := A.prodMap (ContinuousLinearMap.id ℝ Y)
  have hM : jac M = jac A := by
    unfold M
    rw [jac_prodMap, jac_id, mul_one]
  have hdM : finrank ℝ (B × Y) = finrank ℝ (C × Y) := by
    rw [finrank_prod, finrank_prod, hd']
  rw [← finrank_prod] at hd
  rw [← hM, ← jac_comp' hdM, ← jac_comp' hd]
  have hp' : HasFDerivAt (fun x => p (g x)) _ x := hp.hasFDerivAt.comp x hg.hasFDerivAt
  rw [(hf.hasFDerivAt.prodMk hp').fderiv, (hf'.hasFDerivAt.prodMk hp.hasFDerivAt).fderiv]
  exact congrArg jac (DFunLike.ext _ _ fun v => Prod.ext (DFunLike.congr_fun h.symm v) rfl)

private theorem piecewiseCarries_chart_aux {e : OpenPartialHomeomorph (C × Y) F}
    {w : E → ℝ≥0∞} (he : IsFiberChart f' e)
    (hd : finrank ℝ E ≤ finrank ℝ F) (hs' : s.Nonempty)
    (hs : MeasurableSet s) (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g x)
    (hf : s ⊆ regFiber f b) (hm : MapsTo g s (e.target ∩ regFiber f' c))
    (h : ∀ x ∈ s, ∃ A : B →L[ℝ] C, 0 < jac A ∧
      (fderiv ℝ f' (g x)).comp (fderiv ℝ g x) = A.comp (fderiv ℝ f x) ∧
      w x = ENNReal.ofReal (jac (fderiv ℝ g x) / jac A)) :
    PiecewiseCarries ((fiberVol f b).withDensity w) (fiberVol f' c) g s := by
  obtain ⟨z, hz⟩ := hs'
  obtain ⟨_, hAz, _⟩ := h z hz
  have hd' := jac_finrank hAz
  have he' := he.finrank_eq (e.map_target (hm hz).1)
  have hd₁ : finrank ℝ E ≤ finrank ℝ B + finrank ℝ Y := by rwa [hd', ← he']
  -- Use free coordinates of the target as coordinates on the source.
  have hc := piecewiseCarries_coordinates (g := fiberCoord e ∘ g) hd₁ hs hf
    (fun x hx => (he.contDiffAt_coord (hm hx).1).comp x (hg x hx))
  have hw : PiecewiseCarries ((fiberVol f b).withDensity w)
      (volume.withDensity (fun y => jacDensity e (c, y))) (fiberCoord e ∘ g) s := by
    refine hc.withDensity_mul ((measurable_jacDensity _).comp measurable_subtype_coe)
      (fun _ _ => ENNReal.ofReal_lt_top) (fun x hx => ?_)
    obtain ⟨A, hA, hder, hw⟩ := h x hx
    have hx' := hm hx
    have hj := jac_transverse he' hd' ((hf hx).1.1.differentiableAt one_ne_zero)
      ((hg x hx).differentiableAt one_ne_zero) (hx'.2.1.1.differentiableAt one_ne_zero)
      ((he.contDiffAt_coord hx'.1).differentiableAt one_ne_zero) hder
    refine (ENNReal.ofReal_mul (jac_nonneg _)).symm.trans ((congrArg ENNReal.ofReal ?_).trans hw.symm)
    change jac (fderiv ℝ (fun x => (f x, fiberCoord e (g x))) x) *
      jac (fderiv ℝ e (c, fiberCoord e (g x))) = _
    rw [eq_div_iff hA.ne', mul_comm _ (jac A), ← mul_assoc, hj,
      mul_right_comm, he.jac_coord_mul hx', one_mul]
  exact ((he.carries c).piecewiseCarries.comp hw ((he.mapsTo_coord c).comp hm)).congr
    (fun _ hx => he.leftInvOn_coord c (hm hx))

/-- General form. `g` is C¹ at the points of interest and respects fiber membership.
`A` is its transverse derivative there along the fiber, required to exist and be bijective.
Singularities of the derivative along the fiber are allowed. -/
theorem piecewiseCarries_fiberVol {w : E → ℝ≥0∞}
    (hd : finrank ℝ E ≤ finrank ℝ F)
    (hs : MeasurableSet s) (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g x)
    (hm : ∀ x ∈ s, g x ∈ regFiber f' c ↔ x ∈ regFiber f b)
    (h : ∀ x ∈ s ∩ regFiber f b, ∃ A : B →L[ℝ] C, 0 < jac A ∧
      (fderiv ℝ f' (g x)).comp (fderiv ℝ g x) = A.comp (fderiv ℝ f x) ∧
      w x = ENNReal.ofReal (jac (fderiv ℝ g x) / jac A)) :
    PiecewiseCarries ((fiberVol f b).withDensity w) (fiberVol f' c) g s := by
  have hr := measurableSet_regFiber f b
  have hc : ContinuousOn g s := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  apply PiecewiseCarries.split (regFiber f b)
  · refine .of_locally fun x hx => ?_
    obtain ⟨e, he, hxe⟩ := exists_fiberChart ((hm x hx.1).mpr hx.2).1
    let t := g ⁻¹' e.target
    refine ⟨t, (hg x hx.1).continuousAt (e.open_target.mem_nhds hxe), ?_⟩
    have hi := hs.inter hr
    exact piecewiseCarries_chart_aux he hd ⟨x, hx, hxe⟩
      ((measurable_restrict_iff hi).mp (hc.mono inter_subset_left).domRestrict.measurable
        e.open_target.measurableSet)
      (fun y hy => hg y hy.1.1) (inter_subset_left.trans inter_subset_right)
      (fun y hy => ⟨hy.2, (hm y hy.1.1).mpr hy.1.2⟩)
      (fun y hy => h y hy.1)
  · refine .of_null (hs.diff hr) (hc.mono sdiff_subset).domRestrict.measurable
      (withDensity_absolutelyContinuous _ _ ?_) ?_
    · exact measure_mono_null (t := (regFiber f b)ᶜ) (fun _ hx => hx.2) (ae_mem_regFiber f b)
    · have him : g '' (s \ regFiber f b) ⊆ (regFiber f' c)ᶜ :=
        image_subset_iff.mpr fun x hx => (hm x hx.1).not.mpr hx.2
      exact measure_mono_null him (ae_mem_regFiber f' c)

/-- Rank transport under an affine change of the constraint values. -/
theorem mem_regFiber_iff {x : E} {A : B →L[ℝ] C}
    (hg : ContDiffAt ℝ 1 g x) (hd : 0 < jac (fderiv ℝ g x)) (hA : 0 < jac A)
    (h : ∀ᶠ y in 𝓝 x, f' (g y) - c = A (f y - b)) :
    g x ∈ regFiber f' c ↔ x ∈ regFiber f b :=
  (regFiber_comp_iff (f := g) ⟨hg, (jac_pos.mp hd).2⟩).symm.trans
    (regFiber_affine_iff (jac_pos.mp hA) h)

theorem carries_fiberVol {A : B →L[ℝ] C}
    (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) (hi : InjOn g s)
    (hd : ∀ x ∈ s, 0 < jac (fderiv ℝ g x)) (hA : 0 < jac A)
    (h : ∀ x ∈ s, f' (g x) - c = A (f x - b)) :
    Carries ((fiberVol f b).withDensity
      (fun x => ENNReal.ofReal (jac (fderiv ℝ g x) / jac A))) (fiberVol f' c) g s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact .empty
  have hg' (x) (hx : x ∈ s) := hg.contDiffAt (hs.mem_nhds hx)
  have h' (x) (hx : x ∈ s) := (hs.eventually_mem hx).mono h
  have hm (x) (hx : x ∈ s) := mem_regFiber_iff (hg' x hx) (hd x hx) hA (h' x hx)
  refine (piecewiseCarries_fiberVol (jac_finrank (hd z hz)).le hs.measurableSet hg' hm
    (fun x hx => ⟨A, hA, ?_, rfl⟩)).carries hi
  have ha := regFiber_of_affine (g := f' ∘ g) hx.2 (jac_pos.mp hA).2 (h' x hx.1)
  rw [← fderiv_comp x (((hm x hx.1).mpr hx.2).1.1.differentiableAt one_ne_zero)
    ((hg' x hx.1).differentiableAt one_ne_zero)]
  exact ha.2

theorem carries_fiberVol_smul {A : B →L[ℝ] C} {r : ℝ}
    (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) (hi : InjOn g s)
    (hr : 0 < r) (hd : ∀ x ∈ s, jac (fderiv ℝ g x) = r * jac A) (hA : 0 < jac A)
    (h : ∀ x ∈ s, f' (g x) - c = A (f x - b)) :
    Carries (ENNReal.ofReal r • fiberVol f b) (fiberVol f' c) g s := by
  have hd' (x) (hx : x ∈ s) := (hd x hx).symm ▸ mul_pos hr hA
  refine (carries_fiberVol hs hg hi hd' hA h).congr_measure ?_ rfl
  rw [← withDensity_const]
  refine restrict_withDensity_congr _ hs.measurableSet fun x hx => ?_
  exact congrArg ENNReal.ofReal ((div_eq_iff hA.ne').mpr (hd x hx))

theorem carries_fiberVol_of_jac_eq {A : B →L[ℝ] C}
    (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) (hi : InjOn g s)
    (hd : ∀ x ∈ s, jac (fderiv ℝ g x) = jac A) (hA : 0 < jac A)
    (h : ∀ x ∈ s, f' (g x) - c = A (f x - b)) :
    Carries (fiberVol f b) (fiberVol f' c) g s := by
  have := carries_fiberVol_smul hs hg hi one_pos (fun x hx => by rw [hd x hx, one_mul]) hA h
  rwa [ENNReal.ofReal_one, one_smul] at this

theorem carries_fiberVol_of_jac_one {f' : F → B}
    (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) (hi : InjOn g s)
    (hd : ∀ x ∈ s, jac (fderiv ℝ g x) = 1)
    (h : ∀ x ∈ s, f' (g x) = f x) (b : B) :
    Carries (fiberVol f b) (fiberVol f' b) g s := by
  refine carries_fiberVol_of_jac_eq (A := .id ℝ B) hs hg hi
    (fun x hx => (hd x hx).trans jac_id.symm) (by rw [jac_id]; exact one_pos) ?_
  intro x hx
  rw [h x hx]
  rfl

theorem Carries.restrict_eq_id {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {s : Set α} (h : Carries μ ν _root_.id s) :
    μ.restrict s = ν.restrict s := by
  have := h.map_restrict
  rwa [Measure.map_id, image_id] at this

theorem fiberVol_affine_restrict {g : E → C} {A : B →L[ℝ] C}
    (hs : IsOpen s) (hA : jac A = 1) (h : ∀ x ∈ s, g x - c = A (f x - b)) :
    (fiberVol g c).restrict s = (fiberVol f b).restrict s :=
  (carries_fiberVol_of_jac_eq hs contDiffOn_id (injOn_id _)
    (fun _ _ => by rw [fderiv_id, jac_id, hA]) (hA.symm ▸ one_pos) h).restrict_eq_id.symm

theorem fiberVol_linear {g : E → C} {A : B →L[ℝ] C}
    (hA : jac A = 1) (h : ∀ x, g x = A (f x)) (hc : c = A b) :
    fiberVol g c = fiberVol f b := by
  rw [← Measure.restrict_univ (μ := fiberVol g c), ← Measure.restrict_univ (μ := fiberVol f b)]
  exact fiberVol_affine_restrict isOpen_univ hA (fun x _ => by rw [h x, hc, map_sub])

theorem fiberVol_restrict_congr {f' : E → B}
    (hs : IsOpen s) (h : EqOn f f' s) (b : B) :
    (fiberVol f b).restrict s = (fiberVol f' b).restrict s :=
  (carries_fiberVol_of_jac_one hs contDiffOn_id (injOn_id _)
    (fun _ _ => by rw [fderiv_id, jac_id]) (fun _ hx => (h hx).symm) b).restrict_eq_id

theorem IsFiberChart.coord_null_iff {e : OpenPartialHomeomorph (B × Y) E}
    (he : IsFiberChart f e) (hs : s ⊆ e.target ∩ regFiber f b) :
    fiberVol f b s = 0 ↔ volume (fiberCoord e '' s) = 0 := by
  have ht : fiberCoord e '' s ⊆ fiberSource e b :=
    image_subset_iff.mpr fun _ hx => he.mapsTo_coord b (hs hx)
  have h := he.image_null_iff ht
  rwa [((he.leftInvOn_coord b).mono hs).image_image] at h

/-- A lower-dimensional smooth image is null. -/
theorem fiberVol_image_zero (hd : finrank ℝ F + finrank ℝ B < finrank ℝ E)
    {g : F → E} {t : Set F} (hg : DifferentiableOn ℝ g t)
    (f : E → B) (b : B) :
    fiberVol f b (g '' t) = 0 := by
  have hc : fiberVol f b (regFiber f b)ᶜ = 0 := ae_mem_regFiber f b
  rw [← measure_inter_conull hc]
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨e, he, hxe⟩ := exists_fiberChart hx.2.1
  refine ⟨_, inter_mem_nhdsWithin _ (e.open_target.mem_nhds hxe),
    (he.coord_null_iff (fun _ hy => ⟨hy.2, hy.1.2⟩)).mpr ?_⟩
  rw [inter_assoc, ← image_inter_preimage, image_image]
  have he' : DifferentiableOn ℝ (fiberCoord e) e.target :=
    fun _ hy => ((he.contDiffAt_coord hy).differentiableAt one_ne_zero).differentiableWithinAt
  rw [he.finrank_eq (e.map_target hxe), add_comm (finrank ℝ F)] at hd
  exact volume_image_zero (Nat.lt_of_add_lt_add_left hd)
    (he'.comp (hg.mono inter_subset_left) (fun _ hy => hy.2.2))

/-! ## Using parametrizations -/

/-- A parametrization from `y` to a point of the fiber with coordinates `p(x)=y`.
The density is computed using the forward Jacobian, avoiding differentiating `i`. -/
theorem carries_fiberVol_param {t : Set F} {i : F → E} {p : E → F} {w : F → ℝ≥0∞}
    (ht : MeasurableSet t) (hi : Measurable (t.domRestrict i))
    (hl : LeftInvOn p i t) (hb : ∀ y ∈ t, f (i y) = b)
    (hc : ∀ y ∈ t, ContDiffAt ℝ 1 (fun x => (f x, p x)) (i y))
    (hw : ∀ y ∈ t, jacDensity (fun x => (f x, p x)) (i y) * w y = 1) :
    Carries (volume.withDensity w) (fiberVol f b) i t := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact .empty
  have hm := (Carries.map volume ht hi hl.injOn).measurableSet_image
  have hj (y) (hy : y ∈ t) : 0 < jac (fderiv ℝ (fun x => (f x, p x)) (i y)) :=
    ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (hw y hy)))
  have hd := jac_finrank (hj z hz)
  rw [finrank_prod] at hd
  have hs : i '' t ⊆ regFiber f b := by
    rintro _ ⟨y, hy, rfl⟩
    have hr : i y ∈ regularSet (fun x => (f x, p x)) :=
      ⟨hc y hy, (jac_pos.mp (hj y hy)).2⟩
    have hr' := regularSet_comp regularSet_fst hr
    exact ⟨hr', hb y hy⟩
  have hl' : LeftInvOn i p (i '' t) := hl.rightInvOn_image
  have ha := (piecewiseCarries_coordinates (g := p) hd.le hm hs
    (by rintro _ ⟨y, hy, rfl⟩; exact (hc y hy).snd)).carries hl'.injOn
  rw [← hl.image_image]
  exact (ha.withDensity_cancel ((measurable_jacDensity _).comp measurable_subtype_coe)
    (by rintro _ ⟨y, hy, rfl⟩; rw [hl hy]; exact hw y hy)).symm hl'

/-! ## More Jacobian rules -/

omit [BorelSpace E] [BorelSpace F] [FiniteDimensional ℝ F]
  [Measure.IsAddHaarMeasure (volume : Measure F)] in
theorem jac_eq_one_of_norm {L : E →L[ℝ] F} (hs : Function.Surjective L)
    (hn : ∀ x, ‖L x‖ = ‖x‖)
    (hb : volume (Metric.ball (0 : E) 1) = volume (Metric.ball (0 : F) 1)) :
    jac L = 1 := by
  have hi : Function.Injective L :=
    (injective_iff_map_eq_zero _).mpr fun x hx => norm_eq_zero.mp (by rw [← hn, hx, norm_zero])
  have hm : L '' Metric.ball 0 1 = Metric.ball 0 1 := by
    ext y
    obtain ⟨x, rfl⟩ := hs y
    rw [hi.mem_set_image, mem_ball_zero_iff, mem_ball_zero_iff, hn]
  have hpos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [jac_def, ite_eq_left (show Function.Bijective L from ⟨hi, hs⟩), hm,
    Measure.real, ← hb]
  exact div_self hpos.ne'

theorem volume_ball_prod {X Z : Type*} [PseudoMetricSpace X] [Zero X] [MeasureSpace X]
    [PseudoMetricSpace Z] [Zero Z] [MeasureSpace Z] [SFinite (volume : Measure Z)] (r : ℝ) :
    volume (Metric.ball (0 : X × Z) r) =
      volume (Metric.ball (0 : X) r) * volume (Metric.ball (0 : Z) r) := by
  change volume (Metric.ball ((0 : X), (0 : Z)) r) = _
  rw [← ball_prod_same]
  exact Measure.prod_prod _ _

theorem jac_prodProdProdComm :
    jac (ContinuousLinearEquiv.prodProdProdComm ℝ E B F C :
      ((E × B) × F × C) →L[ℝ] (E × F) × B × C) = 1 := by
  apply jac_eq_one_of_norm
  · exact (ContinuousLinearEquiv.prodProdProdComm ℝ E B F C).surjective
  · intro x
    exact max_max_max_comm ‖x.1.1‖ ‖x.2.1‖ ‖x.1.2‖ ‖x.2.2‖
  · simp only [volume_ball_prod]
    exact mul_mul_mul_comm _ _ _ _

theorem jac_fderiv_postcomp {A : B →L[ℝ] C} (h : jac A = 1)
    {x : E} (hf : DifferentiableAt ℝ f x) :
    jac (fderiv ℝ (A ∘ f) x) = jac (fderiv ℝ f x) := by
  rw [(A.hasFDerivAt.comp x hf.hasFDerivAt).fderiv,
    jac_comp' (jac_finrank (h.symm ▸ one_pos)) A, h, one_mul]

theorem jac_fderiv_prod_fst {f : E × F → B} {x : E × F} (hf : DifferentiableAt ℝ f x) :
    jac (fderiv ℝ (fun z => (f z, z.1)) x) = jac (fderiv ℝ (fun y => f (x.1, y)) x.2) :=
  (jac_fderiv_postcomp jac_prodComm (differentiableAt_fst.prodMk hf)).trans
    (jac_fderiv_fst_prod hf)

/-! ## Graphs -/

/-- Solving the constraint for the second coordinate `y`. The resulting graph carries
volume with density the inverse Jacobian of the constraint in `y`. Works even for
measurable branch choices; nonsingularity is needed only on the graph. -/
theorem carries_fiberVol_graph {f : E × F → B}
    (hs : MeasurableSet s) (hg : Measurable (s.domRestrict g))
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f (x, g x)) (hb : ∀ x ∈ s, f (x, g x) = b)
    (hd : ∀ x ∈ s, 0 < jac (fderiv ℝ (fun y => f (x, y)) (g x))) :
    Carries (volume.withDensity
      (fun x => ENNReal.ofReal ((jac (fderiv ℝ (fun y => f (x, y)) (g x)))⁻¹)))
      (fiberVol f b) (fun x => (x, g x)) s := by
  refine carries_fiberVol_param (p := Prod.fst) hs (measurable_subtype_coe.prodMk hg)
    (fun _ _ => rfl) hb (fun x hx => (hf x hx).prodMk contDiffAt_fst) ?_
  intro x hx
  unfold jacDensity
  rw [← ENNReal.ofReal_mul (jac_nonneg _),
    jac_fderiv_prod_fst ((hf x hx).differentiableAt one_ne_zero)]
  exact (congrArg ENNReal.ofReal (mul_inv_cancel₀ (hd x hx).ne')).trans ENNReal.ofReal_one

/-! ## Empty constraints -/

local notation "O" => (Fin 0 → ℝ)

omit [BorelSpace E] in
theorem jac_inl_zeroDim : jac (ContinuousLinearMap.inl ℝ E O) = 1 := by
  apply jac_eq_one_of_norm
  · exact fun z => ⟨z.1, Prod.ext rfl (Subsingleton.elim _ _)⟩
  · intro x
    change max ‖x‖ ‖(0 : O)‖ = ‖x‖
    rw [norm_zero, max_eq_left (norm_nonneg _)]
  · rw [volume_ball_prod, Measure.volume_pi_eq_dirac (0 : O),
      Measure.dirac_apply_of_mem (Metric.mem_ball_self one_pos), mul_one]

theorem jac_inr_zeroDim : jac (ContinuousLinearMap.inr ℝ O E) = 1 := by
  change jac ((ContinuousLinearEquiv.prodComm ℝ E O : E × O →L[ℝ] O × E).comp
    (ContinuousLinearMap.inl ℝ E O)) = 1
  rw [jac_comp' (by rw [finrank_prod, finrank_prod, add_comm]),
    jac_prodComm, jac_inl_zeroDim, mul_one]

theorem fiberVol_prod_zeroDim_right (f : E → B) (g : E → O) (b : B) (o : O) :
    fiberVol (fun x => (f x, g x)) (b, o) = fiberVol f b :=
  fiberVol_linear jac_inl_zeroDim (fun _ => Prod.ext rfl (Subsingleton.elim _ _))
    (Prod.ext rfl (Subsingleton.elim _ _))

theorem fiberVol_prod_zeroDim_left (g : E → O) (f : E → B) (o : O) (b : B) :
    fiberVol (fun x => (g x, f x)) (o, b) = fiberVol f b :=
  fiberVol_linear jac_inr_zeroDim (fun _ => Prod.ext (Subsingleton.elim _ _) rfl)
    (Prod.ext (Subsingleton.elim _ _) rfl)

theorem fiberVol_linear_param (i : F → E) (hi : Measurable i)
    (A : E →L[ℝ] B × F) (hA : jac A = 1) (h : ∀ y, A (i y) = (b, y)) :
    fiberVol (fun x => (A x).1) b = volume.map i := by
  suffices Carries volume (fiberVol (fun x => (A x).1) b) i univ by
    have hae := ae_mem_regFiber (fun x => (A x).1) b
    have hm := this.map_restrict
    rw [Measure.restrict_univ, Measure.restrict_eq_self_of_ae_mem] at hm
    · exact hm.symm
    exact hae.mono fun x hx => ⟨(A x).2, trivial,
      (jac_pos.mp (hA.symm ▸ one_pos)).1 ((h _).trans (Prod.ext hx.2.symm rfl))⟩
  rw [← withDensity_one (μ := (volume : Measure F))]
  refine carries_fiberVol_param (p := fun x => (A x).2)
    MeasurableSet.univ (hi.comp measurable_subtype_coe)
    (fun y _ => congrArg Prod.snd (h y)) (fun y _ => congrArg Prod.fst (h y))
    (fun _ _ => A.contDiff.contDiffAt) ?_
  intro y _
  change ENNReal.ofReal (jac (fderiv ℝ A (i y))) * 1 = 1
  rw [mul_one, A.fderiv, hA, ENNReal.ofReal_one]

theorem fiberVol_zeroDim (f : E → Fin 0 → ℝ) (b : Fin 0 → ℝ) :
    fiberVol f b = volume := by
  rw [show f = fun _ => 0 from funext fun _ => Subsingleton.elim _ _]
  exact (fiberVol_linear_param (b := b) id measurable_id (ContinuousLinearMap.inr ℝ O E)
    jac_inr_zeroDim (fun _ => Prod.ext (Subsingleton.elim _ _) rfl)).trans Measure.map_id

theorem fiberVol_id (b : B) :
    fiberVol id b = Measure.dirac b := by
  refine (fiberVol_linear_param (fun _ => b) measurable_const (ContinuousLinearMap.inl ℝ B O)
    jac_inl_zeroDim (fun _ => Prod.ext rfl (Subsingleton.elim _ _))).trans ?_
  rw [Measure.volume_pi_eq_dirac (0 : O)]
  exact Measure.map_dirac' measurable_const 0

/-! ## Product rule

Compare on products of chart patches. We use the corresponding product
parametrizations; the Jacobian splits up to a rearrangement. Since many
spaces are involved here, package the Jacobian condition.
-/

-- At x we have f(x)=b with corresponding inverse Jacobian w.
private def InvJacAt (f : E → B) (x : E) (b : B) (w : ℝ≥0∞) : Prop :=
  f x = b ∧ ContDiffAt ℝ 1 f x ∧ jacDensity f x * w = 1

private theorem InvJacAt.prod {x : E} {x' : F} {w w' : ℝ≥0∞}
    (h : InvJacAt f x b w) (h' : InvJacAt f' x' c w') :
    InvJacAt (Prod.map f f') (x, x') (b, c) (w * w') := by
  refine ⟨Prod.ext h.1 h'.1, h.2.1.prodMap h'.2.1, ?_⟩
  unfold jacDensity
  rw [(HasFDerivAt.prodMap (x, x') (h.2.1.differentiableAt one_ne_zero).hasFDerivAt
    (h'.2.1.differentiableAt one_ne_zero).hasFDerivAt).fderiv, jac_prodMap,
    ENNReal.ofReal_mul (jac_nonneg _), mul_mul_mul_comm, h.2.2, h'.2.2, mul_one]

private theorem InvJacAt.post {x : E} {w : ℝ≥0∞} {A : B →L[ℝ] C}
    (h : InvJacAt f x b w) (hA : jac A = 1) :
    InvJacAt (A ∘ f) x (A b) w := by
  refine ⟨congrArg A h.1, A.contDiff.contDiffAt.comp _ h.2.1, ?_⟩
  unfold jacDensity
  rw [jac_fderiv_postcomp hA (h.2.1.differentiableAt one_ne_zero)]
  exact h.2.2

private theorem restrict_eq_param {t : Set F} {i : F → E} {w : F → ℝ≥0∞}
    {μ : Measure E} (hc : Carries (volume.withDensity w) μ i t) (p : E → F)
    (h : ∀ y ∈ t, InvJacAt (fun x => (f x, p x)) (i y) (b, y) (w y)) :
    (fiberVol f b).restrict (i '' t) = μ.restrict (i '' t) := by
  have h' := carries_fiberVol_param (f := f) (b := b) (p := p)
    hc.measurableSet hc.measurable_restrict
    (fun y hy => congrArg Prod.snd (h y hy).1)
    (fun y hy => congrArg Prod.fst (h y hy).1)
    (fun y hy => (h y hy).2.1) (fun y hy => (h y hy).2.2)
  exact h'.map_restrict.symm.trans hc.map_restrict

variable {e : OpenPartialHomeomorph (B × Y) E}

private theorem IsFiberChart.invJacAt (he : IsFiberChart f e) {y : Y}
    (hy : y ∈ fiberSource e b) :
    InvJacAt (fun x => (f x, fiberCoord e x)) (fiberParam e b y) (b, y) (jacDensity e (b, y)) := by
  have hx : fiberParam e b y ∈ e.target ∩ regFiber f b :=
    (he.image b).subset (mem_image_of_mem _ hy)
  have hl := leftInvOn_fiberParam e b hy
  refine ⟨Prod.ext hx.2.2 hl, hx.2.1.1.prodMk (he.contDiffAt_coord hx.1), ?_⟩
  have hj := he.jac_coord_mul hx
  rw [hl] at hj
  unfold jacDensity
  rw [← ENNReal.ofReal_mul (jac_nonneg _), hj, ENNReal.ofReal_one]

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasureSpace Z]
  [FiniteDimensional ℝ Z] [BorelSpace Z] [Measure.IsAddHaarMeasure (volume : Measure Z)]

private theorem restrict_prod_patch {e' : OpenPartialHomeomorph (C × Z) F}
    (he : IsFiberChart f e) (he' : IsFiberChart f' e') (b : B) (c : C) :
    (fiberVol (Prod.map f f') (b, c)).restrict
      ((e.target ∩ regFiber f b) ×ˢ (e'.target ∩ regFiber f' c)) =
    ((fiberVol f b).prod (fiberVol f' c)).restrict
      ((e.target ∩ regFiber f b) ×ˢ (e'.target ∩ regFiber f' c)) := by
  rw [← he.image, ← he'.image, ← prodMap_image_prod]
  have hc := (he.carries b).prod (he'.carries c)
  have hm : Measurable (fun y => jacDensity e (b, y)) :=
    (measurable_jacDensity _).comp (measurable_const.prodMk measurable_id)
  have hm' : Measurable (fun y => jacDensity e' (c, y)) :=
    (measurable_jacDensity _).comp (measurable_const.prodMk measurable_id)
  rw [prod_withDensity hm hm'] at hc
  refine restrict_eq_param hc (Prod.map (fiberCoord e) (fiberCoord e')) ?_
  rintro ⟨y, z⟩ ⟨hy, hz⟩
  have h := ((he.invJacAt hy).prod (he'.invJacAt hz)).post jac_prodProdProdComm
  exact h

theorem fiberVol_prodMap (f : E → B) (f' : F → C) (b : B) (c : C) :
    fiberVol (Prod.map f f') (b, c) = (fiberVol f b).prod (fiberVol f' c) := by
  have hae := ae_mem_regFiber (Prod.map f f') (b, c)
  rw [regFiber_prodMap] at hae
  have hm := (measurableSet_regFiber f b).prod (measurableSet_regFiber f' c)
  have hae' : ∀ᵐ x ∂(fiberVol f b).prod (fiberVol f' c),
      x ∈ regFiber f b ×ˢ regFiber f' c :=
    (Measure.ae_prod_iff_ae_ae hm).mpr ((ae_mem_regFiber f b).mono fun _ hx =>
      (ae_mem_regFiber f' c).mono fun _ hy => ⟨hx, hy⟩)
  refine measure_eq_of_restrict_local hae hae' (fun x hx => ?_)
  obtain ⟨e, he, hxe⟩ := exists_fiberChart hx.1.1
  obtain ⟨e', he', hxe'⟩ := exists_fiberChart hx.2.1
  have ho := e.open_target.prod e'.open_target
  refine ⟨_, ho.mem_nhds ⟨hxe, hxe'⟩, hm.inter ho.measurableSet, ?_⟩
  rw [inter_comm, prod_inter_prod]
  exact restrict_prod_patch he he' b c

theorem fiberVol_comp_fst (f : E → B) (b : B) :
    fiberVol (fun z : E × F => f z.1) b = (fiberVol f b).prod volume := by
  let g : F → O := 0
  have h := fiberVol_prodMap f g b 0
  rw [fiberVol_zeroDim] at h
  exact (fiberVol_prod_zeroDim_right (f ∘ Prod.fst) (g ∘ Prod.snd) b 0).symm.trans h

theorem fiberVol_comp_snd (f : E → B) (b : B) :
    fiberVol (fun z : F × E => f z.2) b = volume.prod (fiberVol f b) := by
  let g : F → O := 0
  have h := fiberVol_prodMap g f 0 b
  rw [fiberVol_zeroDim] at h
  exact (fiberVol_prod_zeroDim_left (g ∘ Prod.fst) (f ∘ Prod.snd) 0 b).symm.trans h

end OAI.MathematicalPhysics.NewtonianGravity
