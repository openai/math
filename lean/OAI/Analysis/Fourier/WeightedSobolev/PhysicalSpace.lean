module

public import OAI.Analysis.Fourier.WeightedSobolev.HartleySpace.Signature
public import OAI.Analysis.Fourier.WeightedSobolev.HartleyTransform

/-!
# Physical representation and Sobolev embedding

The fields have L² representatives by Hartley inversion; where possible
we use the continuous representative. For order at least two, Hartley
coefficients are integrable by Cauchy-Schwarz; this gives bounded
continuous fields with quantitative estimates. To be precise it is
`hartleyTransform` (the unweighted coefficients) integrable here, not `coeff`.

Also reflection and postcomposition, H⁰ inner product, and a comparison
theorem in Fourier rather than Hartley variables (`FourierDescription`).
-/

open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section
open _root_.MeasureTheory Filter
open scoped Real RealInnerProductSpace Topology

namespace WeightedSobolev.HartleySpace

open scoped FastNormed FastVector FastLp FastSob

section

open scoped BoundedContinuousFunction

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Weight}

/-! ## Representation -/

theorem toL2_ae (f : HartleySpace w E) : (f.toL2 : R3 → E) =ᵐ[volume] f := by
  unfold toFun rep
  split
  · rename_i h
    exact h.choose_spec.2.symm
  · rfl

/-- A continuous representative is always used if it exists. -/
theorem coe_eq {f : HartleySpace w E} {g : R3 → E} (hg : Continuous g)
    (he : (f : R3 → E) =ᵐ[volume] g) : (f : R3 → E) = g := by
  have h : ∃ k : R3 → E, Continuous k ∧ k =ᵐ[volume] f.toL2 :=
    ⟨g, hg, ((toL2_ae f).trans he).symm⟩
  have hf : Continuous f := by
    unfold toFun rep
    rw [dite_eq_left h]
    exact h.choose_spec.1
  exact (hf.ae_eq_iff_eq volume hg).mp he

theorem memLp (f : HartleySpace w E) : MemLp f 2 volume :=
  (Lp.memLp _).ae_eq f.toL2_ae

theorem norm_toL2_sq (f : HartleySpace w E) : ‖f.toL2‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [Lp.norm_def, eLpNorm_congr_ae f.toL2_ae]
  exact eLpNorm_toReal_pow 2 (by decide) f.memLp

/-- Realizing membership. -/
theorem ofFn_ae {g : R3 → E} (hg : MemSob w g) :
    (ofFn w g : R3 → E) =ᵐ[volume] g :=
  realizing_spec (p := fun f : HartleySpace w E => (f : R3 → E) =ᵐ[volume] g) hg

theorem coe_ofFn {g : R3 → E} (hg : MemSob w g) (hc : Continuous g) :
    (ofFn w g : R3 → E) = g :=
  coe_eq hc (ofFn_ae hg)

theorem coeff_H0 (f : Sobolev 0 E) : f.coeff = f.hartleyTransform :=
  Lp.ext (by simpa using coeff_ae f)

section
variable [FiniteDimensional ℝ E]

theorem hartley_smul {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) (g : SpatialL2 E) : hartley (c • g) = c • hartley g :=
  Lp.ext ((hartley_map (c • ContinuousLinearMap.id ℝ E) (f := g)
    (Lp.coeFn_smul c g)).trans (Lp.coeFn_smul c (hartley g)).symm)

@[simp] theorem hartley_toL2 (f : HartleySpace w E) : hartley f.toL2 = f.hartleyTransform :=
  hartley_hartley _

theorem toL2_eq_iff {f : HartleySpace w E} {u : SpatialL2 E} :
    f.toL2 = u ↔ f.hartleyTransform = hartley u :=
  ⟨fun h => h ▸ f.hartley_toL2.symm, fun h => (congrArg hartley h).trans (hartley_hartley _)⟩

theorem toL2_injective : Function.Injective (toL2 (w := w) (E := E)) := by
  intro f g h
  apply hartleyTransform_injective
  rw [← f.hartley_toL2, ← g.hartley_toL2, h]

theorem ext_ae {f g : HartleySpace w E} (h : (f : R3 → E) =ᵐ[volume] g) : f = g :=
  toL2_injective (Lp.ext (f.toL2_ae.trans (h.trans g.toL2_ae.symm)))

-- Not an @[ext] lemma: the class assumptions are needed.
theorem ext {f g : HartleySpace w E} (h : ∀ x, f x = g x) : f = g :=
  ext_ae (Eventually.of_forall h)

theorem exists_toL2_iff (g : SpatialL2 E) :
    (∃ f : HartleySpace w E, f.toL2 = g) ↔ MemLp (fun ξ => w ξ • hartley g ξ) 2 volume := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [hartley_toL2]
    exact f.hasHart.memLp
  · intro hm
    exact ⟨_, toL2_eq_iff.mpr (Lp.ext (HasHartleyTransform.ofHart hm).ae)⟩

theorem toL2_smul {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] (c : 𝕜) (f : HartleySpace w E) :
    (c • f).toL2 = c • f.toL2 := by
  rw [toL2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hartleyTransform_smul, hartley_smul]

theorem toL2_surjective : Function.Surjective (toL2 (w := .polynomial 0) (E := E)) := by
  intro g
  refine (exists_toL2_iff g).mpr ?_
  simpa only [Weight.polynomial_zero_apply, one_smul] using Lp.memLp (hartley g)

/-- Membership criterion for L² fields. -/
theorem memSob_iff (g : SpatialL2 E) :
    MemSob w g ↔ MemLp (fun ξ => w ξ • hartley g ξ) 2 volume := by
  rw [← exists_toL2_iff]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, Lp.ext (f.toL2_ae.trans hf)⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, f.toL2_ae.symm⟩

private theorem coeff_polynomial_zero (f : Sobolev 0 E) : f.coeff = hartley f.toL2 := by
  rw [hartley_toL2, coeff_H0]

theorem tendsto_polynomial_zero {ι : Type} {l : Filter ι}
    {f : ι → Sobolev 0 E} {g : Sobolev 0 E}
    (h : Tendsto (fun i => (f i).toL2) l (𝓝 g.toL2)) : Tendsto f l (𝓝 g) := by
  apply tendsto_coeff_iff.mp
  simp only [coeff_polynomial_zero]
  exact (hartley.continuous.tendsto g.toL2).comp h

end

/-! ## Calculations with representatives -/

/-- A physical representative. -/
def HasRepresentative (f : HartleySpace w E) (g : R3 → E) : Prop := (f : R3 → E) =ᵐ[volume] g

theorem hasPhys (f : HartleySpace w E) : HasRepresentative f f := EventuallyEq.rfl

namespace HasRepresentative

variable {f g : HartleySpace w E} {φ ψ : R3 → E}

theorem ae (hf : HasRepresentative f φ) : (f : R3 → E) =ᵐ[volume] φ := hf

theorem congr (hf : HasRepresentative f φ) (h : ∀ x, φ x = ψ x) : HasRepresentative f ψ :=
  hf.ae.trans (Eventually.of_forall h)

theorem toLp (hf : HasRepresentative f φ) : (f.toL2 : R3 → E) =ᵐ[volume] φ :=
  f.toL2_ae.trans hf

theorem of_toL2 (h : (f.toL2 : R3 → E) =ᵐ[volume] φ) : HasRepresentative f φ :=
  f.toL2_ae.symm.trans h

theorem of_hartleyTransform [FiniteDimensional ℝ E]
    (u : SpatialL2 E) (h : f.hartleyTransform = hartley u)
    (he : (u : R3 → E) =ᵐ[volume] φ) : HasRepresentative f φ :=
  of_toL2 ((toL2_eq_iff.mpr h).symm ▸ he)

theorem coe_eq (hf : HasRepresentative f φ) (hc : Continuous φ) : (f : R3 → E) = φ :=
  HartleySpace.coe_eq hc hf

theorem eq [FiniteDimensional ℝ E] (hf : HasRepresentative f φ)
    (hg : HasRepresentative g ψ) (h : ∀ x, φ x = ψ x) :
    f = g :=
  HartleySpace.ext_ae ((hf.congr h).ae.trans hg.ae.symm)

theorem add (hf : HasRepresentative f φ) (hg : HasRepresentative g ψ) :
    HasRepresentative (f + g) (fun x => φ x + ψ x) := of_toL2 <| by
  rw [map_add]
  exact (Lp.coeFn_add ..).trans (hf.toLp.add hg.toLp)

theorem smul [FiniteDimensional ℝ E] {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (hf : HasRepresentative f φ) (c : 𝕜) :
    HasRepresentative (c • f) (fun x => c • φ x) := of_toL2 <| by
  rw [toL2_smul]
  exact (Lp.coeFn_smul ..).trans (hf.toLp.const_smul _)

theorem toWeight (hf : HasRepresentative f φ) {v : Weight} (h : v ≤ w) :
    HasRepresentative (toWeight v f) φ := by
  rw [HasRepresentative, coe_toWeight h]
  exact hf

end HasRepresentative

/-- A realization agrees with any explicit construction. -/
theorem realizing_physical [FiniteDimensional ℝ E] (φ : F → R3 → E) {T : F →L[ℝ] HartleySpace w E}
    (hT : ∀ f, HasRepresentative (T f) (φ f)) :
    realizing (fun L : F →L[ℝ] HartleySpace w E => ∀ f, HasRepresentative (L f) (φ f)) = T :=
  let P := fun L : F →L[ℝ] HartleySpace w E => ∀ f, HasRepresentative (L f) (φ f)
  have h : P (realizing P) := realizing_spec ⟨T, hT⟩
  ContinuousLinearMap.ext fun f => (h f).eq (hT f) (fun _ => rfl)

/-! ## Reflection -/

theorem hartley_reflect [FiniteDimensional ℝ E] (g : SpatialL2 E) :
    hartley (reflectL2 g) = reflectL2 (hartley g) := by
  induction g using L2_induction with
  | hc =>
    exact isClosed_eq (hartley.continuous.comp reflectL2.continuous)
      (reflectL2.continuous.comp hartley.continuous)
  | h g hg =>
    have hi : Integrable (reflectL2 g) :=
      ((mpNeg.integrable_comp hg.1).mpr hg).congr (reflectL2_ae _).symm
    refine Lp.ext ((hartley_ae hi).trans ?_)
    filter_upwards [reflectL2_ae (hartley g), aeNeg (hartley_ae hg)] with ξ h h'
    rw [h, h', hartleyIntegral, hartleyIntegral,
      ← integral_neg_eq_self (fun x => cas (-ξ) x • g x)]
    refine integral_congr_ae ?_
    filter_upwards [reflectL2_ae g] with x e
    rw [e, cas_neg, neg_neg]

private theorem reflect_iff {f g : HartleySpace w E} {φ} (hf : HasHartleyTransform f φ) :
    HasHartleyTransform g (fun ξ => φ (-ξ)) ↔ g.coeff = reflectL2 f.coeff := by
  rw [hart_iff_coeff]
  have h : (reflectL2 f.coeff : R3 → E) =ᵐ[volume] fun ξ => w ξ • φ (-ξ) := by
    refine (reflectL2_ae _).trans ?_
    filter_upwards [aeNeg hf.coeff] with ξ e
    rw [e, w.neg]
  exact ⟨fun e => Lp.ext (e.trans h.symm), fun e => e.symm ▸ h⟩

theorem HasHartleyTransform.reflect {f : HartleySpace w E} {φ} (hf : HasHartleyTransform f φ) :
    HasHartleyTransform (reflect f) (fun ξ => φ (-ξ)) :=
  realizeFrom (HartleySpace.reflect (w := w) (E := E)) rfl
    (liftCoeff w w reflectL2.toContinuousLinearMap)
    (fun _ _ h => (reflect_iff h).mpr rfl) hf

theorem norm_reflect (f : HartleySpace w E) : ‖reflect f‖ = ‖f‖ := by
  rw [← norm_coeff, (reflect_iff f.hasHart).mp f.hasHart.reflect,
    reflectL2.norm_map, norm_coeff]

theorem reflect_ae [FiniteDimensional ℝ E] (f : HartleySpace w E) :
    (reflect f : R3 → E) =ᵐ[volume] fun x => f (-x) := by
  refine HasRepresentative.of_hartleyTransform
    (reflectL2 f.toL2) ?_ ((reflectL2_ae _).trans (aeNeg f.toL2_ae))
  rw [hartley_reflect, hartley_toL2]
  exact Lp.ext (f.hasHart.reflect.ae.trans (reflectL2_ae _).symm)

/-! ## Postcomposition -/

section
variable (L : E →L[ℝ] F)

theorem HasHartleyTransform.map {f : HartleySpace w E}
    {φ} (hf : HasHartleyTransform f φ) (L : E →L[ℝ] F) :
    HasHartleyTransform (map L f) (fun ξ => L (φ ξ)) :=
  hf.multiplier (m := fun _ => L) aestronglyMeasurable_const
    (.of_forall fun _ => (mul_comm ..).le)

theorem map_ae [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (f : HartleySpace w E) :
    (map L f : R3 → F) =ᵐ[volume] fun x => L (f x) := by
  refine (map L f).toL2_ae.symm.trans ?_
  have h : ((map L f).toL2 : _ → _) =ᵐ[volume] fun x => L (f.toL2 x) :=
    hartley_map L (f.hasHart.map L).ae
  exact h.trans (f.toL2_ae.mono fun _ e => congrArg L e)

theorem norm_map_le (f : HartleySpace w E) : ‖map L f‖ ≤ ‖L‖ * ‖f‖ :=
  (map L).le_of_opNorm_le
    (norm_multiplier_le (m := fun _ => L) aestronglyMeasurable_const (norm_nonneg _)
      (Eventually.of_forall fun _ => (mul_comm ..).le)) f

end

theorem HasRepresentative.map [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {f : HartleySpace w E} {φ}
    (hf : HasRepresentative f φ) (L : E →L[ℝ] F) :
    HasRepresentative (map L f) (fun x => L (φ x)) :=
  (map_ae L f).trans (hf.ae.mono fun _ e => congrArg L e)

/-! ## Embedding -/

theorem finrank_R3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin

/-- L² → L¹ bound after multiplying by `⟨r⟩⁻²` (Cauchy-Schwarz). -/
def embedConstant : ℝ := Real.sqrt (∫ ξ, ((Weight.polynomial 2 ξ)⁻¹) ^ 2)

theorem embedConstant_nonneg : 0 ≤ embedConstant := Real.sqrt_nonneg _

theorem mem_inv_polynomial : MemLp (fun ξ => (Weight.polynomial 2 ξ)⁻¹) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    ((Weight.polynomial 2).continuous.inv₀
      (fun ξ => (Weight.pos _ ξ).ne')).aestronglyMeasurable).mpr ?_
  have hi := integrable_rpow_neg_one_add_norm_sq (E := R3) (μ := volume) (r := 4)
    (by rw [finrank_R3]; norm_num)
  have hp : 0 < 2 * π := by positivity
  refine (hi.comp_smul hp.ne').congr (Eventually.of_forall ?_)
  intro ξ
  dsimp only [Pi.inv_apply]
  rw [norm_smul, Real.norm_of_nonneg hp.le, Weight.polynomial_apply,
    Real.sq_sqrt (by positivity), show (-4 : ℝ) / 2 = -2 by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_two, inv_pow]

/-- Pointwise inversion when the transform is integrable. -/
theorem integral_eq [FiniteDimensional ℝ E]
    {f : HartleySpace w E} (hf : Integrable f.hartleyTransform) :
    hartleyIntegral f.hartleyTransform = f :=
  (HasRepresentative.coe_eq (HasRepresentative.of_toL2 (hartley_ae hf))
    (continuous_hartleyIntegral hf)).symm

/-- L¹ norm on the frequency side (used when integrable). -/
def hartL1 (f : HartleySpace w E) : ℝ := ∫ ξ, ‖f.hartleyTransform ξ‖

omit [NormedSpace ℝ F] in
/-- Cauchy-Schwarz lemma for Hartley-side L¹ estimates with two orders to spare. -/
theorem L1_control (f : HartleySpace w E) {g : R3 → F} (hg : AEStronglyMeasurable g volume)
    (h : ∀ ξ, Weight.polynomial 2 ξ * ‖g ξ‖ ≤ w ξ * ‖f.hartleyTransform ξ‖) :
    Integrable g ∧ ∫ ξ, ‖g ξ‖ ≤ embedConstant * ‖f‖ := by
  have hb : ∀ᵐ ξ ∂volume, ‖g ξ‖ ≤ (Weight.polynomial 2 ξ)⁻¹ * ‖f.coeff ξ‖ := by
    filter_upwards [f.hasHart.norm_coeff] with ξ e
    rw [e, le_inv_mul_iff₀ (Weight.pos _ _)]
    exact h ξ
  have hc := (Lp.memLp f.coeff).norm
  have hi := mem_inv_polynomial.integrable_mul hc
  have hi' : Integrable g := hi.mono' hg hb
  refine ⟨hi', (integral_mono_ae hi'.norm hi hb).trans ?_⟩
  rw [← norm_coeff, norm_L2]
  exact integral_mul_le_sqrt_mul_sqrt mem_inv_polynomial hc

section
variable (hw : 2 ≤ w.order)
include hw

theorem hartL1_control (f : HartleySpace w E) :
    Integrable f.hartleyTransform ∧ f.hartL1 ≤ embedConstant * ‖f‖ :=
  L1_control f (Lp.memLp f.hartleyTransform).aestronglyMeasurable fun ξ =>
    mul_le_mul_of_nonneg_right (Weight.le_def.mp (Weight.polynomial_le hw) ξ) (norm_nonneg _)

theorem integrable_hartleyTransform (f : HartleySpace w E) :
    Integrable f.hartleyTransform := (hartL1_control hw f).1

variable [FiniteDimensional ℝ E]

theorem continuous (f : HartleySpace w E) : Continuous f :=
  integral_eq (integrable_hartleyTransform hw f) ▸ continuous_hartleyIntegral
    (integrable_hartleyTransform hw f)

theorem norm_apply_le_L1 (f : HartleySpace w E) (x : R3) : ‖f x‖ ≤ 2 * f.hartL1 := by
  rw [← integral_eq (integrable_hartleyTransform hw f)]
  exact norm_hartleyIntegral (integrable_hartleyTransform hw f) x

theorem add_apply (f g : HartleySpace w E) (x : R3) : (f + g) x = f x + g x :=
  congrFun ((f.hasPhys.add g.hasPhys).coe_eq ((continuous hw f).add (continuous hw g))) x

theorem smul_apply {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] (c : 𝕜) (f : HartleySpace w E) (x : R3) :
    (c • f) x = c • f x :=
  congrFun ((f.hasPhys.smul c).coe_eq (continuous_const.smul (continuous hw f))) x

private theorem norm_bcf_bound {f : HartleySpace w E} {g : R3 →ᵇ E} (h : ∀ x, g x = f x) :
    ‖g‖ ≤ 2 * f.hartL1 :=
  (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (norm_apply_le_L1 hw f 0))).mpr
    fun x => by rw [h]; exact norm_apply_le_L1 hw f x

/-- Continuous embedding into bounded continuous functions. -/
theorem toBoundedContinuous_apply : ∀ (f : HartleySpace w E) x, f.toBoundedContinuous x = f x := by
  let L : HartleySpace w E →ₗ[ℝ] (R3 →ᵇ E) :=
    { toFun := fun f => .ofNormedAddCommGroup _ (continuous hw f) _ (norm_apply_le_L1 hw f)
      map_add' := fun f g => BoundedContinuousFunction.ext (add_apply hw f g)
      map_smul' := fun c f => BoundedContinuousFunction.ext (smul_apply hw c f) }
  refine realizeFrom (toBoundedContinuous (w := w) (E := E)) rfl
    (L.mkContinuous (2 * embedConstant) ?_) (fun _ _ => rfl)
  intro f
  rw [mul_assoc]
  exact (norm_bcf_bound hw (f := f) (fun _ => rfl)).trans
    (mul_le_mul_of_nonneg_left (hartL1_control hw f).2 (by norm_num))

/-- Point evaluation as a continuous linear map (`eval hw x f` is `f x`). -/
protected def eval (x : R3) : HartleySpace w E →L[ℝ] E :=
  ((BoundedContinuousFunction.evalCLM ℝ x).comp toBoundedContinuous).copy
    (fun f : HartleySpace w E => f x)
    (funext fun f => (toBoundedContinuous_apply hw f x).symm)

protected theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → HartleySpace w E) (x : R3) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (HartleySpace.eval hw x) f s

theorem norm_toBoundedContinuous_le (f : HartleySpace w E) : ‖f.toBoundedContinuous‖ ≤ 2 * f.hartL1 :=
  norm_bcf_bound hw (toBoundedContinuous_apply hw f)

theorem neg_apply (f : HartleySpace w E) (x : R3) : (-f) x = -f x :=
  map_neg (HartleySpace.eval hw x) f

theorem sub_apply (f g : HartleySpace w E) (x : R3) : (f - g) x = f x - g x :=
  map_sub (HartleySpace.eval hw x) f g

theorem zero_apply (x : R3) : (0 : HartleySpace w E) x = 0 :=
  map_zero (HartleySpace.eval hw x (E := E))

theorem norm_apply_le (f : HartleySpace w E) (x : R3) : ‖f x‖ ≤ ‖f.toBoundedContinuous‖ := by
  rw [← toBoundedContinuous_apply hw]
  exact f.toBoundedContinuous.norm_coe_le_norm x

theorem reflect_apply (f : HartleySpace w E) (x : R3) : reflect f x = f (-x) :=
  congrFun (coe_eq ((f.continuous hw).comp continuous_neg) (reflect_ae f)) x

theorem map_apply [FiniteDimensional ℝ F] (L : E →L[ℝ] F)
    (f : HartleySpace w E) (x : R3) : map L f x = L (f x) :=
  congrFun (coe_eq (L.continuous.comp (f.continuous hw)) (map_ae L f)) x

end

theorem hartL1_bound : ∃ C : ℝ, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : Weight}, 2 ≤ w.order → ∀ f : HartleySpace w E, f.hartL1 ≤ C * ‖f‖ :=
  ⟨embedConstant, fun hw f => (hartL1_control hw f).2⟩

end

/-!
## Computing inner products in frequency or physical space
-/

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : Weight}

theorem HasHartleyTransform.inner' (𝕜 : Type) [RCLike 𝕜] [InnerProductSpace 𝕜 E]
    {f g : HartleySpace w E} {φ ψ} (hf : HasHartleyTransform f φ) (hg : HasHartleyTransform g ψ) :
    inner 𝕜 f g = ∫ ξ, w ξ ^ 2 • inner 𝕜 (φ ξ) (ψ ξ) := by
  refine (L2.inner_def f.coeff g.coeff).trans (integral_congr_ae ?_)
  filter_upwards [hf.coeff, hg.coeff] with ξ h₁ h₂
  rw [h₁, h₂]
  simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_left, inner_smul_right,
    RCLike.conj_ofReal, smul_eq_mul, RCLike.ofReal_mul, sq, mul_assoc]

theorem HasHartleyTransform.inner {f g : HartleySpace w E} {φ ψ}
    (hf : HasHartleyTransform f φ) (hg : HasHartleyTransform g ψ) :
    ⟪f, g⟫ = ∫ ξ, w ξ ^ 2 * ⟪φ ξ, ψ ξ⟫ :=
  hf.inner' ℝ hg

variable [FiniteDimensional ℝ E]

/-- Plancherel comparison for any weight. See `toL2_norm` for H⁰. -/
theorem norm_toL2 (f : HartleySpace w E) : ‖f.toL2‖ = ‖f.hartleyTransform‖ := norm_hartley _

/-- Isometry between H⁰ and L². See `norm_toL2` for other orders. -/
theorem toL2_norm (u : Sobolev 0 E) : ‖u.toL2‖ = ‖u‖ := by
  rw [norm_toL2, ← coeff_H0, norm_coeff]

section
variable (𝕜 : Type) [RCLike 𝕜] [InnerProductSpace 𝕜 E]

theorem toL2_inner' (u v : Sobolev 0 E) : inner 𝕜 u.toL2 v.toL2 = inner 𝕜 u v :=
  let e : Sobolev 0 E →ₗᵢ[𝕜] SpatialL2 E :=
    { toFun := toL2
      map_add' := map_add _
      map_smul' := toL2_smul
      norm_map' := toL2_norm }
  e.inner_map_map u v

theorem inner_eq_integral' (u v : Sobolev 0 E) :
    inner 𝕜 u v = ∫ x, inner 𝕜 (u x) (v x) := by
  rw [← toL2_inner', L2.inner_def]
  apply integral_congr_ae
  filter_upwards [u.toL2_ae, v.toL2_ae] with x hx hy using congrArg₂ _ hx hy

end

theorem toL2_inner (u v : Sobolev 0 E) : ⟪u.toL2, v.toL2⟫ = ⟪u, v⟫ :=
  toL2_inner' ℝ u v

theorem inner_eq_integral (u v : Sobolev 0 E) : ⟪u, v⟫ = ∫ x, ⟪u x, v x⟫ :=
  inner_eq_integral' ℝ u v

end

/-! ## The complex Fourier description -/

open FourierTransform

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℝ F]

theorem fourierDescription_of_isometry (w : Weight)
    (i : E →L[ℝ] F) (hi : ∀ x, ‖i x‖ = ‖x‖) :
    FourierDescription w (i.compLpL 2 volume) where
  ae := toL2_ae
  injective := toL2_injective
  range u := by
    have h := weighted_fourier i hi w u
    rw [exists_toL2_iff]
    constructor
    · exact fun m => h.symm.trans_lt m
    · exact fun m => h.trans_lt m
  norm f := by
    refine Eq.trans ?_ (weighted_fourier i hi w f.toL2)
    rw [hartley_toL2, ← eLpNorm_congr_ae f.coeff_ae, ← Lp.enorm_def,
      ← ofReal_norm, ← ofReal_norm, norm_coeff]

/-- Real vector fields: the norm after complexification. -/
theorem fourierDescription_real (w : Weight) (d : ℕ) :
    FourierDescription w ((ofRealVec (d := d) ℂ).compLpL 2 volume) :=
  fourierDescription_of_isometry _ _ norm_ofRealVec

/-- Complex fields: the usual weighted Fourier norm. -/
theorem fourierDescription_complex (w : Weight) :
    FourierDescription w (fun f : SpatialL2 F => f) := by
  have h : (fun f : SpatialL2 F => f) = ⇑((ContinuousLinearMap.id ℝ F).compLpL 2 volume) :=
    funext fun f => (Lp.ext ((ContinuousLinearMap.id ℝ F).coeFn_compLpL f)).symm
  exact h.symm ▸ fourierDescription_of_isometry _ _ (fun _ => rfl)

end WeightedSobolev.HartleySpace

end

end OAI.Analysis.Fourier
