module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIDistBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSchAPI
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Compact-test pushforward along a submersion

Characterization by duality. The proof uses only the square change-of-variables
formula and integrating out a Cartesian factor. Stabilize a submersion `p`
with a dummy variable of the target dimension. Near a given point write
`(x, y) ↦ (x+Ly, p(x))`, where `L` splits the differential there. This is a
diffeomorphism in the *same* ambient product, minimizing volume conventions.

* `Submerses.push`: pushforward and duality on tests. The underlying volume
  spaces throughout are finite-dimensional real normed, with Haar volume.
  For a product use e.g. `attribute [local instance] volume_prod_haar`.
* `push_pos`, `push_congr`, `push_fiber`, `dual_clm`, `lift_test`: positivity,
  pointwise comparison on fibers, linear-map tests, right inverse.
* `lintegral_comp_le`: upper bound for lower integral of pullback.
* `push_fubini`, `delta_zero_fubini`: push for the difference map.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology FastInstances

variable {E F G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {U V : Set E} {W : Set G} {p : E → G} {f : E → F} {g : G → F}

namespace Submerses

theorem at_mem (hp : Submerses U p) {x} (hx : x ∈ U) : ContDiffAt ℝ ∞ p x :=
  hp.smooth.contDiffAt (hp.isOpen.mem_nhds hx)

protected theorem continuousOn (hp : Submerses U p) : ContinuousOn p U :=
  hp.smooth.continuousOn

theorem mono (hp : Submerses U p) (hV : IsOpen V) (h : V ⊆ U) : Submerses V p :=
  ⟨hV, hp.smooth.mono h, fun x hx => hp.surj x (h hx)⟩

theorem comp {q : G → H} (hq : Submerses W q) (hp : Submerses U p) (h : MapsTo p U W) :
    Submerses U (q ∘ p) := by
  refine ⟨hp.isOpen, hq.smooth.comp hp.smooth h, fun x hx => ?_⟩
  rw [fderiv_comp x ((hq.at_mem (h hx)).differentiableAt (by simp))
    ((hp.at_mem hx).differentiableAt (by simp))]
  exact (hq.surj _ (h hx)).comp (hp.surj x hx)

theorem clm (p : E →L[ℝ] G) (h : Function.Surjective p) (hU : IsOpen U) :
    Submerses U p :=
  ⟨hU, p.contDiff.contDiffOn, fun x _ => by rw [p.hasFDerivAt.fderiv]; exact h⟩

theorem pre (hp : Submerses U p) (e : H ≃L[ℝ] E) :
    Submerses (e ⁻¹' U) (p ∘ e) :=
  hp.comp (clm e.toContinuousLinearMap e.surjective (hp.isOpen.preimage e.continuous))
    (fun _ hx => hx)

theorem split (hp : Submerses U p) {O : Set H} (hO : IsOpen O) {q : H → G}
    (hq : ContDiffOn ℝ ∞ q O) :
    Submerses (U ×ˢ O) (fun z => (p z.1 - q z.2, z.2)) := by
  refine ⟨hp.isOpen.prod hO, ((hp.smooth.comp contDiffOn_fst
    (fun _ hz => hz.1)).sub (hq.comp contDiffOn_snd (fun _ hz => hz.2))).prodMk
    contDiffOn_snd, fun z hz => ?_⟩
  have hd := (((hp.at_mem hz.1).differentiableAt (by simp)).hasFDerivAt.comp z
    hasFDerivAt_fst).sub (((hq.contDiffAt (hO.mem_nhds hz.2)).differentiableAt
      (by simp)).hasFDerivAt.comp z hasFDerivAt_snd) |>.prodMk hasFDerivAt_snd
  simp only [Pi.sub_apply, Function.comp_apply] at hd
  rw [hd.fderiv]
  rintro ⟨a, b⟩
  obtain ⟨x, hx⟩ := hp.surj _ hz.1 (a + fderiv ℝ q z.2 b)
  refine ⟨(x, b), Prod.ext ?_ rfl⟩
  exact sub_eq_of_eq_add hx

theorem diff (hp : Submerses U p) {O : Set H} (hO : IsOpen O) {q : H → G}
    (hq : ContDiffOn ℝ ∞ q O) :
    Submerses (U ×ˢ O) (fun z => p z.1 - q z.2) :=
  (clm (ContinuousLinearMap.fst ℝ G H) (fun _ => ⟨(_, 0), rfl⟩) isOpen_univ).comp
    (hp.split hO hq) (mapsTo_univ ..)

end Submerses

theorem Test.slice' {A : Set (E × G)} {f : E × G → F} (hf : Test A f) (y : G) :
    Test {x | (x, y) ∈ A} (fun x => f (x, y)) := by
  have hK : IsCompact {x | (x, y) ∈ tsupport f} :=
    ((show IsCompact _ from hf.compact).image continuous_fst).of_isClosed_subset
      ((isClosed_tsupport f).preimage (continuous_id.prodMk continuous_const))
      (fun x hx => ⟨(x, y), hx, rfl⟩)
  exact (Test.of_compact hK (hf.smooth.comp (contDiff_id.prodMk contDiff_const))
    (fun _ hx => hf.on_tsupport.out hx)).mono fun _ hx => hf.sub hx

theorem Test.slice {A : Set (E × G)} {f : E × G → F} (hf : Test A f) (x : E) :
    Test {y | (x, y) ∈ A} (fun y => f (x, y)) :=
  (hf.pre (ContinuousLinearEquiv.prodComm ℝ G E)).slice' x

theorem Test.rapid (hf : Test U f) : Rapid f :=
  rapid_of_compact hf.smooth hf.compact

-- All spaces in this file are finite-dimensional and measured ones carry a
-- (not necessarily normalized) Lebesgue measure; to keep the regime uniform,
-- these hypotheses are included also on lemmas not needing them.

set_option linter.unusedSectionVars false

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G] [FiniteDimensional ℝ H]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]

theorem Test.integrable (hf : Test U f) : Integrable f :=
  hf.continuous.integrable_of_hasCompactSupport hf.compact

theorem Test.integrable_clm (hf : Test U f) {L : E → F →L[ℝ] H}
    (hL : ∀ x ∈ U, ContinuousAt L x) :
    Integrable (fun x => L x (f x)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · refine continuous_iff_continuousAt.mpr (fun x => ?_)
    by_cases hx : x ∈ U
    · exact (hL x hx).clm_apply hf.continuous.continuousAt
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [hf.eventually_out hx] with y hy
      simp [hy]
  · refine (show IsCompact _ from hf.compact).of_isClosed_subset (isClosed_tsupport _) ?_
    exact closure_mono (fun x hx => mt (fun h => by simp [h]) hx)

theorem Test.integrable_smul (hf : Test U f) {w : E → ℝ}
    (hw : ∀ x ∈ U, ContinuousAt w x) :
    Integrable (fun x => w x • f x) :=
  hf.integrable_clm (L := fun x => ContinuousLinearMap.lsmul ℝ ℝ (w x))
    (fun _ hx => (ContinuousLinearMap.lsmul ℝ ℝ).continuous.continuousAt.comp (hw _ hx))

private theorem weight (hf : Test U f) (hp : Submerses U p) {w : G → ℝ}
    (hw : Continuous w) :
    Integrable (fun x => w (p x) • f x) :=
  hf.integrable_smul (fun _ hx => hw.continuousAt.comp (hp.at_mem hx).continuousAt)

private theorem dual_ext {x y : F} (h : ∀ L : F →L[ℝ] ℝ, L x = L y) : x = y := by
  let b := Module.finBasis ℝ F
  apply b.repr.injective
  ext i; exact h ((b.coord i).toContinuousLinearMap)

theorem Test.integrable_smul_cont {w : E → ℝ} (hw : Test U w) (hf : Continuous f) :
    Integrable (fun x => w x • f x) :=
  (hw.continuous.smul hf).integrable_of_hasCompactSupport
    ((show IsCompact _ from hw.compact).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_smul_subset_left ..))

theorem le_of_test (hU : IsOpen U) {u v : E → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ w : E → ℝ, Test U w → (∀ x, 0 ≤ w x) →
      (∫ x, w x • u x) ≤ ∫ x, w x • v x)
    {x : E} (hx : x ∈ U) : u x ≤ v x := by
  by_contra! hb
  obtain ⟨w, hw, hw0, e⟩ := test_cutoff (isCompact_singleton (x := x))
    (hU.inter (isOpen_lt hv hu)) (singleton_subset_iff.mpr ⟨hx, hb⟩)
  apply not_lt.mpr (h w (hw.mono inter_subset_left) (fun x => (hw0 x).1))
  rw [← sub_pos, ← integral_sub (hw.integrable_smul_cont hu) (hw.integrable_smul_cont hv)]
  refine integral_pos_of_integrable_nonneg_nonzero (x := x)
    ((hw.continuous.smul hu).sub (hw.continuous.smul hv))
    ((hw.integrable_smul_cont hu).sub (hw.integrable_smul_cont hv)) ?_ ?_
  · intro y
    by_cases hy : y ∈ U ∩ {y | v y < u y}
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (le_of_lt hy.2) (hw0 y).1)
    · simp [hw.out hy]
  · simp [(e x rfl).self_of_nhds, sub_eq_zero, hb.ne']

theorem eq_on_of_test (hU : IsOpen U) {u v : E → F} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ w : E → ℝ, Test U w → (∫ x, w x • u x) = ∫ x, w x • v x) :
    EqOn u v U := by
  intro x hx
  refine dual_ext fun L => ?_
  have e (w : E → ℝ) (hw : Test U w) :
      (∫ x, w x • L (u x)) = ∫ x, w x • L (v x) := by
    simp_rw [← L.map_smul]
    rw [L.integral_comp_comm (hw.integrable_smul_cont hu),
      L.integral_comp_comm (hw.integrable_smul_cont hv), h w hw]
  exact le_antisymm
    (le_of_test hU (L.continuous.comp hu) (L.continuous.comp hv)
      (fun w hw _ => (e w hw).le) hx)
    (le_of_test hU (L.continuous.comp hv) (L.continuous.comp hu)
      (fun w hw _ => (e w hw).ge) hx)

theorem eq_of_test {u v : E → F} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ w : E → ℝ, Test univ w → (∫ x, w x • u x) = ∫ x, w x • v x) :
    u = v :=
  funext (fun _ => eq_on_of_test isOpen_univ hu hv h (mem_univ _))

namespace IsPush

theorem zero (p : E → G) : IsPush p (0 : E → F) 0 :=
  ⟨Test.zero, fun _ _ => by simp⟩

theorem unique {r : G → F} (h : IsPush p f g) (hr : IsPush p f r) : g = r :=
  eq_of_test h.test.continuous hr.test.continuous fun w hw =>
    (h.dual w hw.continuous).symm.trans (hr.dual w hw.continuous)

theorem eq (h : IsPush p f g) : pushD p f = g :=
  unique (Classical.epsilon_spec ⟨g, h⟩) h

theorem add {f' : E → F} {g' : G → F}
    (h : IsPush p f g) (h' : IsPush p f' g') (hp : Submerses U p)
    (hf : Test U f) (hf' : Test U f') :
    IsPush p (f+f') (g+g') := by
  refine ⟨h.test.add h'.test, fun w hw => ?_⟩
  simp only [Pi.add_apply, smul_add]
  rw [integral_add (weight hf hp hw) (weight hf' hp hw),
    integral_add (h.test.integrable_smul (fun _ _ => hw.continuousAt))
      (h'.test.integrable_smul (fun _ _ => hw.continuousAt)),
    h.dual w hw, h'.dual w hw]

theorem nonneg {f : E → ℝ} {g : G → ℝ} (h : IsPush p f g)
    (hf : ∀ x, 0 ≤ f x) (y : G) : 0 ≤ g y := by
  refine le_of_test isOpen_univ continuous_const h.test.continuous ?_ (mem_univ y)
  intro w hw hw0
  rw [← h.dual w hw.continuous]
  simp only [smul_zero, integral_zero]
  exact integral_nonneg (fun x => mul_nonneg (hw0 _) (hf _))

end IsPush

/-! The square case -/

private theorem smooth_det :
    ContDiff ℝ ∞ (fun L : E →L[ℝ] E => L.det) := by
  let b := Module.finBasis ℝ E
  change ContDiff ℝ ∞ (fun L : E →L[ℝ] E => LinearMap.det L.toLinearMap)
  simp_rw [←LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.comp
    (ContinuousLinearMap.apply ℝ E (b i)).contDiff

private theorem smooth_jac {D : E → E} {x} (h : ContDiffAt ℝ ∞ D x) :
    ContDiffAt ℝ ∞ (fun x => (fderiv ℝ D x).det) x :=
  smooth_det.contDiffAt.comp x (h.fderiv_right (by simp))

private theorem square {D : OpenPartialHomeomorph E E}
    (hD : ∀ x ∈ D.source, ContDiffAt ℝ ∞ D x ∧ (fderiv ℝ D x).det ≠ 0)
    (hf : Test D.source f) :
    ∃ g, IsPush D f g ∧ (∀ x ∈ D.source,
      g (D x) = |(fderiv ℝ D x).det|⁻¹ • f x) := by
  classical
  let j x := (fderiv ℝ D x).det
  let F x := |j x|⁻¹ • f x
  let g := D.target.indicator (F ∘ D.symm)
  have eg x (hx : x ∈ D.source) : g (D x) = F x := by simp [g, D.map_source hx, D.left_inv hx]
  have hK := (show IsCompact _ from hf.compact).image_of_continuousOn
    (D.continuousOn.mono hf.sub)
  have he y (hy : y ∉ D '' tsupport f) : g y = 0 := by
    by_cases h : y ∈ D.target
    · have h' : D.symm y ∉ tsupport f := fun h' => hy ⟨_, h', D.right_inv h⟩
      simp [g, h, F, hf.on_tsupport.out h']
    · simp [g, h]
  have hs : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases h : y ∈ D '' tsupport f
    · have hy : y ∈ D.target := by
        obtain ⟨x, hx, rfl⟩ := h; exact D.map_source (hf.sub hx)
      obtain ⟨h1, h2⟩ := hD _ (D.map_target hy)
      have hi := D.contDiffAt_symm
        (f₀' := (fderiv ℝ D (D.symm y)).toContinuousLinearEquivOfDetNeZero h2) hy
        ((h1.differentiableAt (by simp)).hasFDerivAt) h1
      have hF : ContDiffAt ℝ ∞ F (D.symm y) :=
        (((smooth_jac h1).norm ℝ h2).inv (norm_ne_zero_iff.mpr h2)).smul hf.smooth.contDiffAt
      refine (hF.comp y hi).congr_of_eventuallyEq ?_
      filter_upwards [D.open_target.mem_nhds hy] with z hz using indicator_of_mem hz _
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h] with z hz using he z hz
  refine ⟨g, ⟨(Test.of_compact hK hs he).univ, fun w _ => ?_⟩, eg⟩
  symm
  calc
    _ = ∫ y in D '' D.source, w y • g y := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)).symm
      simp [he y (notMem_subset (image_mono hf.sub) hy)]
    _ = ∫ x in D.source, |(fderiv ℝ D x).det| • w (D x) • g (D x) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume D.open_source.measurableSet
        (fun x hx => ((hD x hx).1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
        D.injOn _
    _ = ∫ x in D.source, w (D x) • f x := by
      refine setIntegral_congr_fun D.open_source.measurableSet fun x hx => ?_
      rw [eg x hx, smul_comm]
      exact congrArg _ (smul_inv_smul₀ (abs_ne_zero.mpr (hD x hx).2) _)
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [hf.out hx])

private theorem get_chart {D : E → E}
    (hU : IsOpen U) (hD : ∀ x ∈ U, ContDiffAt ℝ ∞ D x)
    {x} (hx : x ∈ U) (hker : ∀ z, fderiv ℝ D x z = 0 → z = 0) :
    ∃ e : OpenPartialHomeomorph E E, (e : E → E) = D ∧ x ∈ e.source ∧
      ∀ y ∈ e.source, ContDiffAt ℝ ∞ e y ∧ (fderiv ℝ e y).det ≠ 0 := by
  have hd : (fderiv ℝ D x).det ≠ 0 := by
    have u : IsUnit (fderiv ℝ D x).toLinearMap :=
      (LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot'.mpr hker)
    exact (u.map LinearMap.det).ne_zero
  have hfd : HasFDerivAt D
      ((fderiv ℝ D x).toContinuousLinearEquivOfDetNeZero hd : E →L[ℝ] E) x :=
    ((hD x hx).differentiableAt (by simp)).hasFDerivAt
  have hv := (smooth_jac (hD x hx)).continuousAt.eventually_ne hd
  obtain ⟨S, hS, ho, hxS⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) hv)
  exact ⟨((hD x hx).toOpenPartialHomeomorph _ hfd (by simp)).restrOpen S ho, rfl,
    ⟨(hD x hx).mem_toOpenPartialHomeomorph_source hfd (by simp), hxS⟩,
    fun _ hy => ⟨hD _ (hS hy.2).1, (hS hy.2).2⟩⟩

/-! Stabilized chart -/

lemma volume_prod_haar : Measure.IsAddHaarMeasure (volume : Measure (E × G)) := by
  change Measure.IsAddHaarMeasure (Measure.prod volume volume)
  infer_instance

attribute [local instance] volume_prod_haar

private theorem stabilizer (hp : Submerses U p) {x} (hx : x ∈ U) :
    ∃ e : OpenPartialHomeomorph (E × G) (E × G),
      (∀ z, (e z).2 = p z.1) ∧ (x, 0) ∈ e.source ∧
      ∀ y ∈ e.source, ContDiffAt ℝ ∞ e y ∧ (fderiv ℝ e y).det ≠ 0 := by
  obtain ⟨l, hl⟩ := (fderiv ℝ p x).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hp.surj x hx))
  let L := l.toContinuousLinearMap
  let D (z : E × G) := (z.1 + L z.2, p z.1)
  have hs z (hz : z ∈ U ×ˢ (univ : Set G)) : ContDiffAt ℝ ∞ D z :=
    (contDiffAt_fst.add (L.contDiff.comp contDiff_snd).contDiffAt).prodMk
      ((hp.at_mem hz.1).comp z contDiffAt_fst)
  have hd :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, (0 : G)))).add
      (L.hasFDerivAt.comp _ hasFDerivAt_snd)).prodMk
      (((hp.at_mem hx).differentiableAt (by simp)).hasFDerivAt.comp (x, (0 : G)) hasFDerivAt_fst)
  have hk z (hz : fderiv ℝ D (x, 0) z = 0) : z = 0 := by
    rw [show fderiv ℝ D (x, 0) = _ from hd.fderiv] at hz
    have h1 : z.1 + L z.2 = 0 := congrArg Prod.fst hz
    have h2 : fderiv ℝ p x z.1 = 0 := congrArg Prod.snd hz
    have h3 : fderiv ℝ p x (L z.2) = z.2 := DFunLike.congr_fun hl z.2
    have h := congrArg (fderiv ℝ p x) h1
    rw [map_add, h2, h3, map_zero, zero_add] at h
    exact Prod.ext (by rwa [h, map_zero, add_zero] at h1) h
  obtain ⟨e, he, h⟩ := get_chart (hp.isOpen.prod isOpen_univ) hs ⟨hx, trivial⟩ hk
  exact ⟨e, (fun z => by rw [he]), h⟩

/-- A fixed vector in the target lifts locally to a smooth vector field. -/
theorem Submerses.local_vector (hp : Submerses U p) {x} (hx : x ∈ U) (v : G) :
    ∃ V : E → E, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ V y ∧ fderiv ℝ p y (V y) = v := by
  obtain ⟨e, he, hx', he'⟩ := stabilizer hp hx
  let k z := (e.symm z).1
  refine ⟨fun y => fderiv ℝ k (e (y, 0)) (0, v), ?_⟩
  have hy₀ : ∀ᶠ y in 𝓝 x, (y, (0 : G)) ∈ e.source :=
    (continuous_id.prodMk continuous_const).continuousAt
      (e.open_source.mem_nhds hx')
  filter_upwards [hp.isOpen.mem_nhds hx, hy₀] with y hy hy'
  have hy'' := e.map_source hy'
  obtain ⟨h1, h2⟩ := he' _ (e.map_target hy'')
  have hi : ContDiffAt ℝ ∞ k (e (y, 0)) :=
    (e.contDiffAt_symm
      (f₀' := (fderiv ℝ e _).toContinuousLinearEquivOfDetNeZero h2) hy''
      ((h1.differentiableAt (by simp)).hasFDerivAt) h1).fst
  refine ⟨((hi.fderiv_right (by simp)).comp y
    ((he' _ hy').1.comp y (contDiffAt_id.prodMk contDiffAt_const))).clm_apply
    contDiffAt_const, ?_⟩
  have eo : p ∘ k =ᶠ[𝓝 (e (y, 0))] Prod.snd := by
    filter_upwards [e.open_target.mem_nhds hy''] with z hz
    exact (he _).symm.trans (congrArg Prod.snd (e.right_inv hz))
  have ei : k (e (y, 0)) = y := congrArg Prod.fst (e.left_inv hy')
  have eh := eo.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (show DifferentiableAt ℝ p _ from
    ei.symm ▸ ((hp.at_mem hy).differentiableAt (by simp))) (hi.differentiableAt (by simp)),
    ei, hasFDerivAt_snd.fderiv] at eh
  exact DFunLike.congr_fun eh (0, v)

/-! Integrating out a factor -/

theorem test_mass (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ χ : E → ℝ, Test U χ ∧ (∀ x, 0 ≤ χ x) ∧ 0 < χ x ∧ ∫ y, χ y = 1 := by
  obtain ⟨a, ha, ha0, he⟩ := test_cutoff isCompact_singleton hU (singleton_subset_iff.mpr hx)
  have he' : a x = 1 := (he x rfl).self_of_nhds
  let m := ∫ y, a y
  have hm : 0 < m := integral_pos_of_integrable_nonneg_nonzero (x := x) ha.continuous ha.integrable
    (fun x => (ha0 x).1) (by rw [he']; exact one_ne_zero)
  exact ⟨m⁻¹ • a, ha.smul _,
    fun x => mul_nonneg (inv_pos.mpr hm).le (ha0 x).1,
    by simpa [he'] using hm,
    by simp only [Pi.smul_apply, integral_smul]; exact inv_mul_cancel₀ hm.ne'⟩

section Project

variable [SchAPI]

private theorem marginal {f : E × G → F} (hf : Test univ f) :
    Test univ (fun y => ∫ x, f (x, y)) := by
  have hK := (show IsCompact _ from hf.compact).image continuous_snd
  refine (Test.of_compact hK
    hf.rapid.rapInt_slice.rapid_integral.smooth (fun y hy => ?_)).univ
  simp [show ∀ x, f (x, y) = 0 from fun x => hf.on_tsupport.out (fun h => hy ⟨_, h, rfl⟩)]

/-- On a small patch, push exists with a more precise formula through a
dummy variable. The last assertion is just for the positivity argument below. -/
private theorem local_push (hp : Submerses U p) {x} (hx : x ∈ U) :
    ∃ A ∈ 𝓝 x, ∀ ⦃f : E → F⦄, Test A f →
    ∃ D : E × G → E × G, ∃ χ : G → ℝ, ∃ b : E × G → F,
      IsPush p f (fun y => ∫ t, b (t, y)) ∧
      IsPush D (fun z => χ z.2 • f z.1) b ∧
      (∀ u, 0 ≤ χ u) ∧ ∃ t a, (0 : ℝ) < a ∧ b (t, p x) = a • f x := by
  obtain ⟨e, he, hx', hD⟩ := stabilizer hp hx
  obtain ⟨A, hA, B, hB, h⟩ := mem_nhds_prod_iff.mp (e.open_source.mem_nhds hx')
  obtain ⟨χ, hχ, hχ0, hχp, hχ1⟩ := test_mass isOpen_interior (mem_interior_iff_mem_nhds.mpr hB)
  refine ⟨A, hA, fun f hf => ?_⟩
  have ht : Test e.source (fun z => χ z.2 • f z.1) :=
    (hf.tensor (hχ.mono interior_subset) (ContinuousLinearMap.lsmul ℝ ℝ).flip).mono h
  obtain ⟨b, hb, eq⟩ := square hD ht
  refine ⟨e, χ, b, ⟨marginal hb.test, fun w hw => ?_⟩, hb, hχ0, ?_⟩
  · have hw' := hw.comp (continuous_snd (X := E))
    calc
      _ = ∫ z : E × G, χ z.2 • w (p z.1) • f z.1 := by
        exact (show _ = (∫ y, χ y) • (∫ x, w (p x) • f x) by rw [hχ1, one_smul]).trans
          ((integral_prod_swap _).symm.trans (integral_prod_smul χ (fun x => w (p x) • f x))).symm
      _ = ∫ z, w (e z).2 • χ z.2 • f z.1 := by
        simp_rw [he]; congr 1; ext z; rw [smul_comm]
      _ = ∫ z, w z.2 • b z := hb.dual _ hw'
      _ = ∫ y, ∫ t, w y • b (t, y) := integral_prod_symm _
        (hb.test.integrable_smul (fun _ _ => hw'.continuousAt))
      _ = _ := by simp only [integral_smul]
  · refine ⟨(e (x, 0)).1, _, mul_pos (inv_pos.mpr (abs_pos.mpr (hD _ hx').2)) hχp, ?_⟩
    rw [← show (e (x, 0)).2 = p x from he _, Prod.eta, eq _ hx', mul_smul]

namespace Submerses

theorem push (hp : Submerses U p) (hf : Test U f) :
    IsPush p f (pushD p f) := by
  apply Classical.epsilon_spec
  refine hf.induction (P := fun f => ∃g, IsPush p f g) ⟨_, IsPush.zero _⟩ ?_ (fun x hx => ?_)
  · rintro f g hf hg ⟨_, h⟩ ⟨_, h'⟩
    exact ⟨_, h.add h' hp hf hg⟩
  · obtain ⟨A, hA, h⟩ := local_push (F := F) hp (hf.sub hx)
    refine ⟨A, hA, fun f hf => ?_⟩
    obtain ⟨_, _, _, h', _⟩ := h (hf.mono inter_subset_right)
    exact ⟨_, h'⟩

omit [SchAPI] in
theorem push_zero (_hp : Submerses U p) :
    pushD p (0 : E → F) = 0 :=
  (IsPush.zero p).eq

theorem push_add (hp : Submerses U p) {f' : E → F} (hf : Test U f) (hf' : Test U f') :
    pushD p (f+f') = pushD p f + pushD p f' :=
  ((hp.push hf).add (hp.push hf') hp hf hf').eq

theorem push_sub (hp : Submerses U p) {f' : E → F} (hf : Test U f) (hf' : Test U f') :
    pushD p (f-f') = pushD p f - pushD p f' := by
  rw [eq_sub_iff_add_eq, ← hp.push_add (hf.subtract hf') hf', sub_add_cancel]

/-- Strict positivity of a push on fibers meeting the strict positivity
set. Split off a test to which the more precise `local_push` formula applies. -/
theorem push_pos (hp : Submerses U p) {f : E → ℝ} (hf : Test U f)
    (hf0 : ∀ x, 0 ≤ f x) {x} (hx : 0 < f x) :
    0 < pushD p f (p x) := by
  have hxU := hf.sub (subset_closure (show x ∈ Function.support f from hx.ne'))
  obtain ⟨A, hA, h⟩ := local_push (F := ℝ) hp hxU
  obtain ⟨j, hj, hj0, e⟩ := test_cutoff (isCompact_singleton (x := x))
    isOpen_interior (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hA))
  have hi : Test U (j*f) := hf.mul_left (fun _ _ => hj.smooth.contDiffAt)
  obtain ⟨D, χ, b, hb, h', hχ, t, a, ha, eq⟩ := h ((hj.mul_right
    (fun _ _ => hf.smooth.contDiffAt)).mono interior_subset)
  have hjx : j x = 1 := (e _ rfl).self_of_nhds
  have hbpos : 0 < b (t, p x) := by simpa [eq, hjx] using mul_pos ha hx
  have hs := h'.test.slice' (p x)
  have hl : 0 < pushD p (j*f) (p x) := by
    rw [hb.eq]
    exact integral_pos_of_integrable_nonneg_nonzero hs.continuous hs.integrable
      (fun _ => h'.nonneg (fun _ => mul_nonneg (hχ _) (mul_nonneg (hj0 _).1 (hf0 _))) _)
      hbpos.ne'
  refine hl.trans_le (sub_nonneg.mp ?_)
  rw [← Pi.sub_apply, ← hp.push_sub hf hi]
  exact (hp.push (hf.subtract hi)).nonneg
    (fun x => sub_nonneg.mpr (mul_le_of_le_one_left (hf0 x) (hj0 x).2)) _

/-- Uniqueness characterization, testing against smooth compactly supported
scalar functions. -/
theorem push_eq (hp : Submerses U p) (hf : Test U f)
    (hg : Continuous g)
    (h : ∀ w : G → ℝ, Test univ w →
      (∫ x, w (p x) • f x) = ∫ y, w y • g y) :
    pushD p f = g := by
  refine eq_of_test (hp.push hf).test.continuous hg (fun w hw => ?_)
  rw [← (hp.push hf).dual w hw.continuous, h w hw]

theorem push_post (hp : Submerses U p) (hf : Test U f) (L : F →L[ℝ] H) :
    pushD p (fun x => L (f x)) = (fun y => L (pushD p f y)) := by
  refine hp.push_eq (hf.post L) (L.continuous.comp (hp.push hf).test.continuous)
    (fun w hw => ?_)
  simp_rw [← L.map_smul]
  rw [L.integral_comp_comm (weight hf hp hw.continuous),
    L.integral_comp_comm (hw.integrable_smul_cont (hp.push hf).test.continuous),
    (hp.push hf).dual w hw.continuous]

theorem push_smul (hp : Submerses U p) (hf : Test U f) (r : ℝ) :
    pushD p (r • f) = r • pushD p f :=
  hp.push_post hf (ContinuousLinearMap.lsmul ℝ ℝ r)

theorem push_nonneg (hp : Submerses U p) {f : E → ℝ} (hf : Test U f)
    {y} (hy : ∀ x, p x = y → 0 ≤ f x) :
    0 ≤ pushD p f y := by
  obtain ⟨j, hj, hj0, e⟩ := test_cutoff hf.compact hp.isOpen hf.sub
  have aux (r) (hr : 0 < r) : -r * pushD p j y ≤ pushD p f y := by
    let K := tsupport f ∩ {x | f x ≤ -r}
    have hK : IsCompact K :=
      (show IsCompact _ from hf.compact).inter_right (isClosed_le hf.continuous continuous_const)
    have hW := (hK.image_of_continuousOn (hp.continuousOn.mono
      (inter_subset_left.trans hf.sub))).isClosed.isOpen_compl
    have hy' : y ∈ (p '' K)ᶜ := by
      rintro ⟨x, hx, h⟩
      exact (hy x h).not_gt (lt_of_le_of_lt hx.2 (neg_neg_of_pos hr))
    rw [← smul_eq_mul, ← Pi.smul_apply, ← hp.push_smul hj]
    have hi := hj.smul (-r)
    refine le_of_test hW (hp.push hi).test.continuous (hp.push hf).test.continuous
      (fun w hw hw0 => ?_) hy'
    rw [← (hp.push hi).dual w hw.continuous, ← (hp.push hf).dual w hw.continuous]
    refine integral_mono (weight hi hp hw.continuous) (weight hf hp hw.continuous)
      (fun x => ?_)
    change w (p x) * (-r * j x) ≤ w (p x) * f x
    by_cases hx : x ∈ K
    · simp [hw.out (x := p x) (fun h => h ⟨_, hx, rfl⟩)]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 _)
    by_cases h : x ∈ tsupport f
    · have hjx : j x = 1 := (e _ h).self_of_nhds
      rw [hjx, mul_one]
      exact le_of_not_ge (fun hn => hx ⟨h, hn⟩)
    · rw [hf.on_tsupport.out h]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (hj0 x).1
  have ht : Tendsto (fun r : ℝ => -r * pushD p j y) (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [neg_zero, zero_mul] using hr.neg.mul_const (pushD p j y)
  exact le_of_tendsto ht (mem_of_superset self_mem_nhdsWithin (fun _ h => aux _ h))

theorem push_le (hp : Submerses U p) {f g : E → ℝ} (hf : Test U f) (hg : Test U g)
    {y} (hy : ∀ x, p x = y → f x ≤ g x) :
    pushD p f y ≤ pushD p g y := by
  rw [← sub_nonneg, ← Pi.sub_apply, ← hp.push_sub hg hf]
  exact hp.push_nonneg (hg.subtract hf) (fun x h => sub_nonneg.mpr (hy x h))

theorem push_congr (hp : Submerses U p) {f' : E → F} (hf : Test U f) (hf' : Test U f')
    {y} (hy : ∀ x, p x = y → f x = f' x) :
    pushD p f y = pushD p f' y := by
  refine dual_ext fun L => ?_
  rw [← show _ = _ from congrFun (hp.push_post hf L) y,
    ← show _ = _ from congrFun (hp.push_post hf' L) y]
  exact le_antisymm (hp.push_le (hf.post L) (hf'.post L)
      (fun x h => (congrArg L (hy x h)).le))
    (hp.push_le (hf'.post L) (hf.post L) (fun x h => (congrArg L (hy x h)).ge))

theorem push_vanish (hp : Submerses U p) (hf : Test U f)
    {y} (hy : ∀ x, p x = y → f x = 0) :
    pushD p f y = 0 := by
  rw [hp.push_congr hf Test.zero hy, hp.push_zero]; rfl

theorem test_push (hp : Submerses U p) (hf : Test U f) :
    Test (p '' tsupport f) (pushD p f) :=
  Test.of_compact
    ((show IsCompact _ from hf.compact).image_of_continuousOn (hp.continuousOn.mono hf.sub))
    (hp.push hf).test.smooth (fun _ hy =>
      hp.push_vanish hf (fun x hx => hf.on_tsupport.out (fun h => hy ⟨x, h, hx⟩)))

theorem integral_push (hp : Submerses U p) (hf : Test U f) :
    ∫ y, pushD p f y = ∫ x, f x := by
  simpa using ((hp.push hf).dual _ (continuous_const (y := 1))).symm

/-- If `a` transforms from `f` by a linear map on the fiber over `y`, its push
at `y` transforms by that same map. -/
theorem push_fiber (hp : Submerses U p) (hf : Test U f) {a : E → H} (ha : Test U a)
    (L : F →L[ℝ] H) {y} (hy : ∀ x, p x = y → a x = L (f x)) :
    pushD p a y = L (pushD p f y) := by
  rw [hp.push_congr ha (hf.post L) hy, hp.push_post hf]

theorem dual_clm (hp : Submerses U p) (hf : Test U f)
    {L : G → F →L[ℝ] H} (hL : Continuous L) :
    ∫ x, L (p x) (f x) = ∫ y, L y (pushD p f y) := by
  let b := Module.finBasis ℝ (F →L[ℝ] H)
  let w i y := b.coord i (L y)
  have hw i : Continuous (w i) := (b.coord i).toContinuousLinearMap.continuous.comp hL
  have e y x : L y x = ∑ i, b i (w i y • x) := by
    simp_rw [map_smul]
    change _ = ∑ i, (w i y • b i) x
    rw [←sum_apply]
    exact DFunLike.congr_fun (b.sum_repr (L y)).symm x
  simp_rw [e]
  rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [(b i).integral_comp_comm (weight hf hp (hw i)),
      (b i).integral_comp_comm
        ((hp.push hf).test.integrable_smul (fun _ _ => (hw i).continuousAt)),
      (hp.push hf).dual _ (hw i)]
  · exact fun i _ => (b i).integrable_comp
      ((hp.push hf).test.integrable_smul (fun _ _ => (hw i).continuousAt))
  · exact fun i _ => (b i).integrable_comp (weight hf hp (hw i))

private theorem exists_push_pos (hp : Submerses U p) {K : Set G}
    (hK : IsCompact K) (h : K ⊆ p '' U) :
    ∃ a : E → ℝ, Test U a ∧ (∀ x, 0 ≤ a x) ∧ ∀ y ∈ K, 0 < pushD p a y := by
  refine hK.induction_on (p := fun K => ∃ a : E → ℝ, Test U a ∧ (∀ x, 0 ≤ a x) ∧
    ∀ y ∈ K, 0 < pushD p a y)
    ⟨0, Test.zero, fun _ => le_rfl, fun _ hy => hy.elim⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨a, ha, ha0, he⟩
    exact ⟨a, ha, ha0, fun _ hy => he _ (h hy)⟩
  · rintro _ _ ⟨a, ha, ha0, he⟩ ⟨b, hb, hb0, he'⟩
    refine ⟨a+b, ha.add hb, fun x => add_nonneg (ha0 x) (hb0 x), fun y hy => ?_⟩
    rw [hp.push_add ha hb, Pi.add_apply]
    exact hy.elim
      (fun h => add_pos_of_pos_of_nonneg (he y h) ((hp.push hb).nonneg hb0 _))
      (fun h => add_pos_of_nonneg_of_pos ((hp.push ha).nonneg ha0 _) (he' y h))
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := h hy
    obtain ⟨a, ha, ha0, hx', _⟩ := test_mass hp.isOpen hx
    exact ⟨_, mem_nhdsWithin_of_mem_nhds
      ((hp.push ha).test.continuous.continuousAt.eventually
        (lt_mem_nhds (hp.push_pos ha ha0 hx'))), a, ha, ha0, fun _ h => h⟩

theorem exists_push_one (hp : Submerses U p) {K : Set G}
    (hK : IsCompact K) (h : K ⊆ p '' U) :
    ∃ a : E → ℝ, Test U a ∧ ∀ y ∈ K, pushD p a y = 1 := by
  obtain ⟨a, ha, _, hk⟩ := hp.exists_push_pos hK h
  let V := {y | 0 < pushD p a y}
  obtain ⟨j, hj, _, e⟩ := test_cutoff hK (show IsOpen V from
    isOpen_lt continuous_const (hp.push ha).test.continuous) (fun _ hy => hk _ hy)
  let w := j * (pushD p a)⁻¹
  have hw : Test V w :=
    hj.mul_right (fun _ hy => (hp.push ha).test.smooth.contDiffAt.inv
      (ne_of_gt hy))
  have ht := ha.smul_left (w := w ∘ p) (fun _ hx =>
    hw.smooth.contDiffAt.comp _ (hp.at_mem hx))
  refine ⟨_, ht, fun y hy => ?_⟩
  rw [hp.push_fiber ha ht (ContinuousLinearMap.lsmul ℝ ℝ (w y))
    (fun x hx => by simp [hx])]
  have hjy : j y = 1 := (e y hy).self_of_nhds
  change (j y * (pushD p a y)⁻¹) * _ = 1
  rw [hjy, one_mul]; exact inv_mul_cancel₀ (hk y hy).ne'

theorem lift_test (hp : Submerses U p) (hg : Test (p '' U) g) :
    ∃ f : E → F, Test U f ∧ pushD p f = g := by
  obtain ⟨a, ha, e⟩ := hp.exists_push_one hg.compact hg.sub
  have ht := ha.smul_right (f := g ∘ p) (fun _ hx =>
    hg.smooth.contDiffAt.comp _ (hp.at_mem hx))
  refine ⟨_, ht, funext fun y => ?_⟩
  rw [hp.push_fiber ha ht ((ContinuousLinearMap.lsmul ℝ ℝ).flip (g y))
    (fun x hx => by simp [hx])]
  change pushD p a y • g y = g y
  by_cases hy : y ∈ tsupport g
  · rw [e y hy, one_smul]
  · rw [hg.on_tsupport.out hy, smul_zero]

open scoped ENNReal NNReal

/-- Lower integral duality. -/
theorem lintegral_dual (hp : Submerses U p) {f : E → ℝ} (hf : Test U f)
    (hf0 : ∀ x, 0 ≤ f x) {w : G → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x, ENNReal.ofReal (f x) * w (p x)) =
    ∫⁻ y, ENNReal.ofReal (pushD p f y) * w y := by
  classical
  let q := U.piecewise p 0
  have hq : Measurable q := hp.continuousOn.measurable_piecewise
    continuousOn_const hp.isOpen.measurableSet
  have hd := hp.push hf
  have h1 := hf.continuous.measurable.ennreal_ofReal
  have h2 := hd.test.continuous.measurable.ennreal_ofReal
  have hm : (volume.withDensity (fun x => ENNReal.ofReal (f x))).map q =
      volume.withDensity (fun y => ENNReal.ofReal (pushD p f y)) := by
    have := isFiniteMeasure_withDensity_ofReal hf.integrable.2
    have := isFiniteMeasure_withDensity_ofReal hd.test.integrable.2
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    rw [integral_map hq.aemeasurable φ.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul h1 (.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul h2 (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hf0 _), ENNReal.toReal_ofReal (hd.nonneg hf0 _)]
    calc
      _ = ∫ x, φ (p x) • f x := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        by_cases hx : x ∈ U
        · simp [q, hx, mul_comm]
        · simp [hf.out hx]
      _ = ∫ y, φ y • pushD p f y := hd.dual _ φ.continuous
      _ = _ := by simp [mul_comm]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (f x) * w (q x) := by
      refine lintegral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ U
      · simp [q, hx]
      · simp [hf.out hx]
    _ = ∫⁻ x, w (q x) ∂(volume.withDensity (fun x => ENNReal.ofReal (f x))) :=
      (lintegral_withDensity_eq_lintegral_mul _ h1 (hw.comp hq)).symm
    _ = _ := by
      rw [← lintegral_map hw hq, hm]
      exact lintegral_withDensity_eq_lintegral_mul _ h2 hw

theorem lintegral_comp_le (hp : Submerses U p) {K : Set E} (hK : IsCompact K) (h : K ⊆ U) :
    ∃ C : ℝ≥0, ∀ ⦃w : G → ℝ≥0∞⦄, Measurable w →
      (∫⁻ x in K, w (p x)) ≤ C * ∫⁻ y, w y := by
  obtain ⟨a, ha, ha0, he⟩ := test_cutoff hK hp.isOpen h
  have hd := (hp.push ha).test
  obtain ⟨c, hc⟩ := ((show IsCompact _ from hd.compact).image hd.continuous).bddAbove
  refine ⟨c.toNNReal, fun w hw => ?_⟩
  rw [← lintegral_indicator hK.measurableSet, ← lintegral_const_mul _ hw]
  apply le_trans _ (le_trans (hp.lintegral_dual ha (fun _ => (ha0 _).1) hw).le _)
  · refine lintegral_mono (fun x => ?_)
    by_cases hx : x ∈ K
    · simp [hx, (he x hx).self_of_nhds]
    · simp [hx]
  · refine lintegral_mono (fun y =>
      mul_le_mul_left (show ENNReal.ofReal (pushD p a y) ≤ ENNReal.ofReal c from ?_) _)
    by_cases hy : y ∈ tsupport (pushD p a)
    · exact ENNReal.ofReal_le_ofReal (hc ⟨y, hy, rfl⟩)
    · simp [hd.on_tsupport.out hy]

variable [MeasureSpace H] [BorelSpace H] [Measure.IsAddHaarMeasure (volume : Measure H)]

theorem push_pre (hp : Submerses U p) (hf : Test U f) (e : H ≃L[ℝ] E)
    (he : MeasurePreserving e volume volume) :
    pushD (p ∘ e) (f ∘ e) = pushD p f :=
  (hp.pre e).push_eq (hf.pre e) (hp.push hf).test.continuous
    (fun w hw => (he.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x => w (p x) • f x)).trans ((hp.push hf).dual w hw.continuous))

/-! Fubini -/

private theorem same_marginal {A : Set (E × H)} {r : E × H → G × H}
    (hr : Submerses A r) {f : E × H → F} (hf : Test A f)
    (h : ∀ z, (r z).2 = z.2) (y : H) :
    ∫ x, f (x, y) = ∫ x, pushD r f (x, y) := by
  have hd := hr.push hf
  refine congrFun (eq_of_test (marginal hf.univ).continuous (marginal hd.test).continuous
    (fun w hw => ?_)) y
  simp_rw [← integral_smul]
  rw [← integral_prod_symm _ (hf.integrable_smul (w := fun z => w z.2)
    (fun _ _ => (hw.continuous.comp continuous_snd).continuousAt)),
    ← integral_prod_symm _ (hd.test.integrable_smul (w := fun z => w z.2)
      (fun _ _ => (hw.continuous.comp continuous_snd).continuousAt))]
  simpa only [Function.comp_apply, h] using! hd.dual _ (hw.continuous.comp continuous_snd)

theorem push_weight (hp : Submerses U p) (hf : Test U f) {w : G → ℝ}
    (hw : ContDiff ℝ ∞ w) :
    pushD p (fun x => w (p x) • f x) = (fun y => w y • pushD p f y) := by
  funext y
  exact hp.push_fiber hf (hf.smul_left (fun _ hx => hw.contDiffAt.comp _ (hp.at_mem hx)))
    (ContinuousLinearMap.lsmul ℝ ℝ (w y)) (fun _ hx => by simp [hx])

variable {O : Set H} {q : H → G} {f : E × H → F}

theorem push_split (hp : Submerses U p) (hO : IsOpen O) (hq : ContDiffOn ℝ ∞ q O)
    (hf : Test (U ×ˢ O) f) (t : G) (y : H) :
    pushD (fun z => (p z.1 - q z.2, z.2)) f (t, y) =
      pushD p (fun x => f (x, y)) (t + q y) := by
  let r (z : E × H) := (p z.1 - q z.2, z.2)
  have hr : Submerses _ r := hp.split hO hq
  have hs := hp.push ((hf.slice' y).mono (fun _ hx => hx.1))
  refine congrFun (eq_of_test (((hr.push hf).test.slice' y).continuous)
    (hs.test.continuous.comp (continuous_id.add continuous_const)) (fun w hw => ?_)) t
  have hw' : ContDiff ℝ ∞ (fun z : G × H => w z.1) := hw.smooth.comp contDiff_fst
  have m := hr.same_marginal (hf.smul_left (fun _ hz =>
    hw'.contDiffAt.comp _ (hr.at_mem hz))) (fun _ => rfl) y
  simp only [Function.comp_apply] at m
  rw [hr.push_weight hf hw'] at m
  calc
    _ = ∫ x, w (p x - q y) • f (x, y) := m.symm
    _ = ∫ s, w (s - q y) • pushD p (fun x => f (x, y)) s :=
      hs.dual _ (hw.continuous.comp (continuous_id.sub continuous_const))
    _ = _ := by rw [← integral_add_right_eq_self _ (q y)]; simp

/-- Fubini for a regular constraint shifted by a parameter. -/
theorem push_fubini (hp : Submerses U p) (hO : IsOpen O) (hq : ContDiffOn ℝ ∞ q O)
    (hf : Test (U ×ˢ O) f) (t : G) :
    pushD (fun z => p z.1 - q z.2) f t =
      ∫ y, pushD p (fun x => f (x, y)) (t + q y) := by
  simp_rw [← hp.push_split hO hq hf]
  let r (z : E × H) := (p z.1 - q z.2, z.2)
  have hd : IsPush r f (pushD r f) := (hp.split hO hq).push hf
  have hs := marginal (hd.test.pre (ContinuousLinearEquiv.prodComm ℝ H G)).univ
  refine congrFun ((hp.diff hO hq).push_eq hf hs.continuous (fun w hw => ?_)) t
  calc
    _ = ∫ z, w z.1 • pushD r f z := hd.dual _ (hw.continuous.comp continuous_fst)
    _ = ∫ s, ∫ y, w s • pushD r f (s, y) :=
      integral_prod _ (hd.test.integrable_smul (fun _ _ =>
        (hw.continuous.comp continuous_fst).continuousAt))
    _ = ∫ s, w s • ∫ y, pushD r f (s, y) := by simp only [integral_smul]

theorem delta_zero_fubini (hp : Submerses U p) (hO : IsOpen O) (hq : ContDiffOn ℝ ∞ q O)
    (hf : Test (U ×ˢ O) f) (v : G) :
    deltaD (fun z => p z.1 - q z.2) v 0 f =
      ∫ y, pushD p (fun x => f (x, y)) (q y) := by
  simpa only [zero_add] using! hp.push_fubini hO hq hf 0

theorem test_for_fubini (hp : Submerses U p) (hO : IsOpen O) (hq : ContDiffOn ℝ ∞ q O)
    (hf : Test (U ×ˢ O) f) (t : G) :
    Test O (fun y => pushD p (fun x => f (x, y)) (t + q y)) := by
  simp_rw [← hp.push_split hO hq hf]
  refine (((hp.split hO hq).test_push hf).slice t).mono ?_
  rintro y ⟨z, hz, e⟩
  have : z.2 = y := congrArg Prod.snd e
  exact this ▸ (hf.sub hz).2

end Submerses

end Project

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
