module

public import OAI.Analysis.Fourier.WeightedSobolev.Definition
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.Holder
import OAI.Algebra.BigOperators.SumPair

/-!
# Coefficient representation, multipliers, and change of weight

This establishes the frequency-side API, independent of the transform
on L². We can construct operators by giving their action on weighted
Hartley coefficients. For multipliers this just multiplies additionally
by a weight ratio.
-/

open OAI.Algebra.BigOperators OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section
open _root_.MeasureTheory Filter
open scoped Real RealInnerProductSpace Topology

namespace WeightedSobolev

open scoped FastNormed FastVector FastLp FastSob

section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem integral_mul_le_sqrt_mul_sqrt {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa [Real.sqrt_eq_rpow, abs_mul] using integral_mul_norm_le_Lp_mul_Lq .two_two
    (μ := μ) (f := f) (g := g) (by simpa using hf) (by simpa using hg)

theorem eLpNorm_toReal_pow {E : Type*} [NormedAddCommGroup E] {f : α → E}
    (n : ℕ) (hn : n ≠ 0) (hf : MemLp f n μ) :
    (eLpNorm f n μ).toReal ^ n = ∫ x, ‖f x‖ ^ n ∂μ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hn) (by simp),
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    Real.rpow_inv_natCast_pow (by positivity) hn]
  simp

end

/-! ## Comparing weights -/

namespace Weight
variable {k l : ℕ} {w v : Weight}

theorem le_def : v ≤ w ↔ ∀ ξ, v ξ ≤ w ξ := Iff.rfl

@[fun_prop] theorem continuous (w : Weight) : Continuous (fun ξ => w ξ) := by
  unfold val
  have : 0 ≤ w.sigma := w.sigma_pos.le
  fun_prop (disch := right; assumption)

theorem polynomial_apply (k : ℕ) (ξ : R3) :
    polynomial k ξ = Real.sqrt (1 + (2 * π * ‖ξ‖) ^ 2) ^ k := by simp [val]

@[simp] theorem polynomial_zero_apply (ξ : R3) : polynomial 0 ξ = 1 := by simp [polynomial_apply]

theorem polynomial_le (h : k ≤ w.order) : polynomial k ≤ w := by
  refine le_def.mpr fun ξ => ?_
  rw [polynomial_apply]
  unfold val
  have hs : 1 ≤ Real.sqrt (1 + (2 * π * ‖ξ‖) ^ 2) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  refine (pow_le_pow_right₀ hs h).trans (le_mul_of_one_le_right (by positivity) ?_)
  have := w.rho_nonneg
  exact Real.one_le_exp (by positivity)

theorem polynomial_mono (h : k ≤ l) : polynomial k ≤ polynomial l := polynomial_le h

theorem one_le (w : Weight) (ξ : R3) : 1 ≤ w ξ := by
  simpa using le_def.mp (polynomial_le (Nat.zero_le w.order)) ξ

theorem pos (w : Weight) (ξ : R3) : 0 < w ξ := one_pos.trans_le (one_le ..)

@[simp] theorem neg (w : Weight) (ξ : R3) : w (-ξ) = w ξ := by simp [val]

@[simp] theorem polynomial_up (k l : ℕ) : (polynomial k).up l = polynomial (k + l) := rfl

@[simp] theorem order_up (w : Weight) (k : ℕ) : (w.up k).order = w.order + k := rfl

theorem up_apply (w : Weight) (k : ℕ) (ξ : R3) :
    w.up k ξ = polynomial k ξ * w ξ := by
  rw [polynomial_apply]
  simp only [val, up, pow_add]
  rw [mul_comm _ (_ ^ k), mul_assoc]

theorem up_mono (h : k ≤ l) (h' : v ≤ w) : v.up k ≤ w.up l := by
  refine le_def.mpr fun ξ => ?_
  rw [up_apply, up_apply]
  exact mul_le_mul (le_def.mp (polynomial_mono h) _) (le_def.mp h' _) (pos ..).le (pos ..).le

theorem le_up (w : Weight) (k : ℕ) : w ≤ w.up k :=
  up_mono (Nat.zero_le k) (le_refl w)

end Weight

namespace HartleySpace

/-! ## L² basics -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem norm_L2_sq (f : SpatialL2 E) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
  eLpNorm_toReal_pow 2 (by decide) (Lp.memLp f)

theorem norm_L2 (f : SpatialL2 E) : ‖f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2) := by
  rw [← norm_L2_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Dominated convergence in L². Use chosen representatives `F'` for
the converging family (so one need not pass to sequences). -/
theorem tendsto_L2 {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → SpatialL2 E} {f : SpatialL2 E}
    (F' : ι → R3 → E) (B : R3 → ℝ)
    (he : ∀ᶠ i in l, (F i : R3 → E) =ᵐ[volume] F' i)
    (hb : MemLp B 2 volume)
    (hd : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖F' i x‖ ≤ B x)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => F' i x) l (𝓝 (f x))) :
    Tendsto F l (𝓝 f) := by
  have hi : Tendsto (fun i => ∫ x, ‖F' i x - f x‖ ^ 2) l (𝓝 (∫ _ : R3, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (B x + ‖f x‖) ^ 2)
      ?_ ?_ (hb.add (Lp.memLp f).norm).integrable_sq ?_
    · filter_upwards [he] with i hi
      exact ((((Lp.memLp (F i)).ae_eq hi).sub (Lp.memLp f)).norm.integrable_sq).1
    · filter_upwards [hd] with i hi
      filter_upwards [hi] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add_left hx _)) _
    · filter_upwards [ht] with x hx
      simpa using ((hx.sub_const (f x)).norm.pow 2)
  rw [integral_zero] at hi
  rw [tendsto_iff_norm_sub_tendsto_zero, ← Real.sqrt_zero]
  apply hi.sqrt.congr'
  filter_upwards [he] with i hi
  rw [norm_L2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hi, Lp.coeFn_sub (F i) f] with x hx hx'
  rw [hx', Pi.sub_apply, hx]

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem mpNeg : MeasurePreserving (fun x : R3 => -x) volume volume :=
  Measure.measurePreserving_neg volume

theorem aeNeg {p : R3 → Prop} (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂volume, p (-x) := mpNeg.quasiMeasurePreserving.ae h

/-! ## L² operators -/

-- A bounded L² multiplier is just a case of the Hölder pairing
-- L∞ × L² → L² (use the evaluation bilinear map).
private theorem symbolL2 {m : R3 → E →L[ℝ] F} {C : ℝ}
    (hm : AEStronglyMeasurable m volume) (hb : ∀ᵐ x ∂volume, ‖m x‖ ≤ C) :
    ∃ L : SpatialL2 E →L[ℝ] SpatialL2 F, ∀ f, (L f : R3 → F) =ᵐ[volume] fun x => m x (f x) := by
  have hu := memLp_top_of_bound hm C hb
  let B := ContinuousLinearMap.id ℝ (E →L[ℝ] F)
  refine ⟨B.holderL volume ⊤ 2 2 (hu.toLp m), fun f => ?_⟩
  rw [ContinuousLinearMap.holderL_apply_apply]
  refine (B.coeFn_holder ..).trans ?_
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx]
  rfl

/-- Multiply by a bounded continuous function in L². -/
def scalarL2 (m : R3 → ℝ) : SpatialL2 E →L[ℝ] SpatialL2 E :=
  realizing fun L => ∀ f, (L f : R3 → E) =ᵐ[volume] fun x => m x • f x

/-- Continuous and bounded by C (for use with scalarL2). -/
structure CBound (m : R3 → ℝ) (C : ℝ) : Prop where
  cont : Continuous m
  le (x) : |m x| ≤ C

theorem norm_scalar_id (r : ℝ) : ‖r • ContinuousLinearMap.id ℝ E‖ ≤ |r| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun _ => norm_smul_le ..

variable {ι : Type} {l : Filter ι}

/-- Strong convergence, from eventual uniform boundedness and
convergence on a dense set. -/
theorem tendsto_clm_dense
    {L : ι → E →L[ℝ] F} {T : E →L[ℝ] F} {s : Set E}
    (C : ℝ) (hb : ∀ᶠ i in l, ∀ x, ‖L i x‖ ≤ C * ‖x‖) (hs : Dense s)
    (ht : ∀ y ∈ s, Tendsto (fun i => L i y) l (𝓝 (T y)))
    {f : ι → E} {x} (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => L i (f i)) l (𝓝 (T x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ho : IsOpen {y | C * dist x y + dist (T y) (T x) < ε} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨y, hy, he⟩ := hs.exists_mem_open ho ⟨x, by simp [hε]⟩
  filter_upwards [hb, (((hf.dist tendsto_const_nhds).const_mul C).add
    ((ht y hy).dist tendsto_const_nhds)).eventually (gt_mem_nhds he)] with i hi h
  refine (dist_triangle _ (L i y) _).trans_lt (lt_of_le_of_lt (add_le_add ?_ le_rfl) h)
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact hi _

namespace CBound
variable {m : R3 → ℝ} {C : ℝ}

theorem ae (h : CBound m C) (f : SpatialL2 E) :
    (scalarL2 m f : R3 → E) =ᵐ[volume] fun x => m x • f x :=
  realizing_spec (symbolL2 (m := fun x => m x • ContinuousLinearMap.id ℝ E)
    (h.cont.aestronglyMeasurable.smul aestronglyMeasurable_const)
    (.of_forall fun x => (norm_scalar_id _).trans (h.le x))) f

theorem norm (h : CBound m C) (f : SpatialL2 E) : ‖scalarL2 m f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h.ae f] with x hx
  rw [hx, norm_smul]
  exact mul_le_mul_of_nonneg_right (h.le _) (norm_nonneg _)

theorem tendsto [l.IsCountablyGenerated] (h : CBound m C)
    {M : ι → R3 → ℝ} (hM : ∀ᶠ i in l, CBound (M i) C)
    (ht : ∀ x, Tendsto (fun i => M i x) l (𝓝 (m x)))
    {f : ι → SpatialL2 E} {g} (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => scalarL2 (M i) (f i)) l (𝓝 (scalarL2 m g)) := by
  refine tendsto_clm_dense C (hM.mono fun _ hi => hi.norm) dense_univ (fun v _ => ?_) hf
  refine tendsto_L2 (fun i x => M i x • v x) (fun x => C * ‖v x‖)
    (hM.mono fun _ hi => hi.ae v) ((Lp.memLp v).norm.const_mul _) ?_ ?_
  · exact hM.mono fun i hi => .of_forall fun x =>
      (norm_smul_le ..).trans (mul_le_mul_of_nonneg_right (hi.le _) (norm_nonneg _))
  · filter_upwards [h.ae v] with x he
    rw [he]
    exact (ht _).smul tendsto_const_nhds

theorem mono (h : CBound m C) {D : ℝ} (he : C ≤ D) : CBound m D :=
  ⟨h.cont, fun x => (h.le x).trans he⟩

end CBound

end

/-! ## Coefficient representation -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w v : Weight}

/-- Lift a map on L² to an action on the Sobolev spaces. -/
def liftCoeff (w v : Weight) (T : SpatialL2 E →L[ℝ] SpatialL2 F) :
    HartleySpace w E →L[ℝ] HartleySpace v F :=
  (coeffLIE ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
    (coeffLIE ℝ).toContinuousLinearEquiv.toContinuousLinearMap

theorem liftCoeff_coeff (T : SpatialL2 E →L[ℝ] SpatialL2 F) (f : HartleySpace w E) :
    (liftCoeff w v T f).coeff = T f.coeff := rfl

theorem tendsto_coeff_iff {ι : Type} {l : Filter ι}
    {f : ι → HartleySpace w E} {g : HartleySpace w E} :
    Tendsto (fun i => (f i).coeff) l (𝓝 g.coeff) ↔ Tendsto f l (𝓝 g) :=
  ((coeffLIE ℝ).isometry.isEmbedding.isInducing.tendsto_nhds_iff).symm

theorem norm_weight (w : Weight) (ξ : R3) (x : E) :
    ‖w ξ • x‖ = w ξ * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (w.pos ξ).le]

theorem deweight_ae :
    ∀ f : HartleySpace w E,
      (f.hartleyTransform : R3 → E) =ᵐ[volume] fun ξ => (w ξ)⁻¹ • f.coeff ξ := by
  let T := scalarL2 (E := E) fun ξ => (w ξ)⁻¹
  refine realizeFrom (hartleyTransform (w := w) (E := E)) rfl
    (T ∘L (coeffLIE ℝ).toContinuousLinearEquiv.toContinuousLinearMap) (fun f => ?_)
  rw [ContinuousLinearMap.comp_apply]
  change (T f.coeff : R3 → E) =ᵐ[volume] _
  apply CBound.ae (C := 1)
  refine ⟨w.continuous.inv₀ fun ξ => (w.pos ξ).ne', fun ξ => ?_⟩
  rw [abs_inv, abs_of_pos (w.pos ξ)]
  exact inv_le_one_of_one_le₀ (w.one_le _)

theorem hart_iff_coeff {f : HartleySpace w E} {h : R3 → E} :
    HasHartleyTransform f h ↔ (f.coeff : R3 → E) =ᵐ[volume] fun ξ => w ξ • h ξ := by
  unfold HasHartleyTransform
  constructor
  · intro e
    filter_upwards [e, deweight_ae f] with ξ e d
    rw [← e, d, smul_inv_smul₀ (w.pos ξ).ne']
  · intro e
    filter_upwards [e, deweight_ae f] with ξ e d
    rw [d, e, inv_smul_smul₀ (w.pos ξ).ne']

theorem coeff_ae (f : HartleySpace w E) :
    (f.coeff : R3 → E) =ᵐ[volume] fun ξ => w ξ • f.hartleyTransform ξ :=
  hart_iff_coeff.mp EventuallyEq.rfl

/-- Dominated convergence in frequency. -/
theorem tendsto_of_hartleyTransform {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → HartleySpace w E} {g : HartleySpace w E} (h : ι → R3 → E) (B : R3 → ℝ)
    (he : ∀ᶠ i in l, HasHartleyTransform (f i) (h i))
    (hb : MemLp (fun ξ => w ξ * B ξ) 2 volume)
    (hd : ∀ᶠ i in l, ∀ᵐ ξ ∂volume, ‖h i ξ‖ ≤ B ξ)
    (ht : ∀ᵐ ξ ∂volume, Tendsto (fun i => h i ξ) l (𝓝 (g.hartleyTransform ξ))) :
    Tendsto f l (𝓝 g) := by
  refine tendsto_coeff_iff.mp (tendsto_L2 (fun i ξ => w ξ • h i ξ) _
    (he.mono fun _ e => hart_iff_coeff.mp e) hb ?_ ?_)
  · filter_upwards [hd] with i hi
    filter_upwards [hi] with ξ h
    rw [norm_weight]
    exact mul_le_mul_of_nonneg_left h (w.pos ξ).le
  · filter_upwards [ht, coeff_ae g] with ξ ht e
    rw [e]
    exact tendsto_const_nhds.smul ht

theorem hartleyTransform_smul {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] (c : 𝕜) (f : HartleySpace w E) :
    (c • f).hartleyTransform = c • f.hartleyTransform := by
  apply Lp.ext
  refine (deweight_ae _).trans ?_
  rw [coeff_smul]
  filter_upwards [Lp.coeFn_smul c f.coeff, Lp.coeFn_smul c f.hartleyTransform, deweight_ae f]
    with ξ e e' d
  rw [e, e', Pi.smul_apply, Pi.smul_apply, d]
  exact smul_comm _ _ _

theorem hartleyTransform_injective : Function.Injective (hartleyTransform (w := w) (E := E)) := by
  intro f g h
  apply coeffEquiv.injective
  refine Lp.ext ((coeff_ae f).trans ?_)
  rw [h]
  exact (coeff_ae g).symm

/-! ## HasHart

We typically calculate with explicit representatives of the unweighted
transform, starting with `f.hasHart` if no other formula. For example,
`(f.hasHart.add g.hasHart).toWeight h` computes the transform of
`toWeight v (f+g)` assuming `h : v ≤ w`. Use `.eq` to finish identities
by pointwise algebra and `.norm_le` to give bounds.
-/

theorem hasHart (f : HartleySpace w E) : HasHartleyTransform f f.hartleyTransform := EventuallyEq.rfl

namespace HasHartleyTransform

variable {f g : HartleySpace w E} {φ ψ : R3 → E}

theorem ae (hf : HasHartleyTransform f φ) : (f.hartleyTransform : R3 → E) =ᵐ[volume] φ := hf

theorem ae_neg (hf : HasHartleyTransform f φ) : ∀ᵐ ξ ∂volume, f.hartleyTransform (-ξ) = φ (-ξ) :=
  aeNeg hf.ae

theorem congr_ae (hf : HasHartleyTransform f φ) (h : φ =ᵐ[volume] ψ) : HasHartleyTransform f ψ :=
  hf.ae.trans h

theorem congr (hf : HasHartleyTransform f φ) (h : ∀ ξ, φ ξ = ψ ξ) : HasHartleyTransform f ψ :=
  hf.congr_ae (Eventually.of_forall h)

theorem zero : HasHartleyTransform (0 : HartleySpace w E) (fun _ => 0) := by
  rw [HasHartleyTransform, map_zero]
  exact Lp.coeFn_zero _ _ _

theorem add (hf : HasHartleyTransform f φ) (hg : HasHartleyTransform g ψ) :
    HasHartleyTransform (f + g) (fun ξ => φ ξ + ψ ξ) := by
  rw [HasHartleyTransform, map_add]
  exact (Lp.coeFn_add ..).trans (hf.ae.add hg.ae)

theorem sub (hf : HasHartleyTransform f φ) (hg : HasHartleyTransform g ψ) :
    HasHartleyTransform (f - g) (fun ξ => φ ξ - ψ ξ) := by
  rw [HasHartleyTransform, map_sub]
  exact (Lp.coeFn_sub ..).trans (hf.ae.sub hg.ae)

theorem neg (hf : HasHartleyTransform f φ) : HasHartleyTransform (-f) (fun ξ => -φ ξ) := by
  rw [HasHartleyTransform, map_neg]
  exact (Lp.coeFn_neg ..).trans hf.ae.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → HartleySpace w E} {φ : ι → R3 → E}
    (h : ∀ i ∈ s, HasHartleyTransform (f i) (φ i)) :
    HasHartleyTransform (∑ i ∈ s, f i) (fun ξ => ∑ i ∈ s, φ i ξ) :=
  (sum_induction₂ (HasHartleyTransform (w := w)
    (E := E)) zero add h).congr fun _ => Finset.sum_apply ..

theorem eq_ae (hf : HasHartleyTransform f φ)
    (hg : HasHartleyTransform g ψ) (h : φ =ᵐ[volume] ψ) : f = g :=
  hartleyTransform_injective (Lp.ext (hf.ae.trans (h.trans hg.ae.symm)))

theorem eq (hf : HasHartleyTransform f φ)
    (hg : HasHartleyTransform g ψ) (h : ∀ ξ, φ ξ = ψ ξ) : f = g :=
  hf.eq_ae hg (Eventually.of_forall h)

protected theorem coe_eq {g : HartleySpace v E}
    (hf : HasHartleyTransform f φ) (hg : HasHartleyTransform g φ) :
    (f : R3 → E) = g :=
  congrArg rep (congrArg hartley (Lp.ext (hf.ae.trans hg.ae.symm)))

theorem coeff (hf : HasHartleyTransform f φ) :
    (f.coeff : R3 → E) =ᵐ[volume] fun ξ => w ξ • φ ξ :=
  hart_iff_coeff.mp hf

theorem memLp (hf : HasHartleyTransform f φ) : MemLp (fun ξ => w ξ • φ ξ) 2 volume :=
  (Lp.memLp f.coeff).ae_eq hf.coeff

theorem norm_eq (hf : HasHartleyTransform f φ) :
    ‖f‖ = (eLpNorm (fun ξ => w ξ • φ ξ) 2 volume).toReal := by
  rw [← norm_coeff, Lp.norm_def, eLpNorm_congr_ae hf.coeff]

theorem norm_coeff (hf : HasHartleyTransform f φ) :
    ∀ᵐ ξ ∂volume, ‖f.coeff ξ‖ = w ξ * ‖φ ξ‖ := by
  filter_upwards [hf.coeff] with ξ e
  rw [e, norm_weight]

theorem norm_le_ae (hf : HasHartleyTransform f φ) {u : HartleySpace v F} {χ : R3 → F}
    (hu : HasHartleyTransform u χ) {C : ℝ}
    (h : ∀ᵐ ξ ∂volume, w ξ * ‖φ ξ‖ ≤ C * (v ξ * ‖χ ξ‖)) :
    ‖f‖ ≤ C * ‖u‖ := by
  rw [← HartleySpace.norm_coeff f, ← HartleySpace.norm_coeff u]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hf.norm_coeff, hu.norm_coeff, h] with ξ e e' h
  rwa [e, e']

theorem norm_le (hf : HasHartleyTransform f φ) {u : HartleySpace v F} {χ : R3 → F}
    (hu : HasHartleyTransform u χ) {C : ℝ}
    (h : ∀ ξ, w ξ * ‖φ ξ‖ ≤ C * (v ξ * ‖χ ξ‖)) :
    ‖f‖ ≤ C * ‖u‖ :=
  hf.norm_le_ae hu (Eventually.of_forall h)

theorem smul {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] (hf : HasHartleyTransform f φ) (c : 𝕜) :
    HasHartleyTransform (c • f) (fun ξ => c • φ ξ) := by
  rw [HasHartleyTransform, hartleyTransform_smul]
  exact (Lp.coeFn_smul ..).trans (hf.ae.const_smul c)

theorem ofHart (h : MemLp (fun ξ => w ξ • φ ξ) 2 volume) :
    HasHartleyTransform (ofHart w φ) φ :=
  realizeFrom (HartleySpace.ofHart w φ) rfl ⟨h.toLp _⟩ (hart_iff_coeff.mpr h.coeFn_toLp)

end HasHartleyTransform

theorem norm_hartleyTransform_le (f : HartleySpace w E) : ‖f.hartleyTransform‖ ≤ ‖f‖ := by
  rw [← norm_coeff]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [f.hasHart.norm_coeff] with ξ e
  rw [e]
  exact le_mul_of_one_le_left (norm_nonneg _) (w.one_le _)

theorem norm_le_of_weighted {f : HartleySpace w E} {g : HartleySpace v F} {C : ℝ}
    (h : ∀ᵐ ξ ∂volume, w ξ * ‖f.hartleyTransform ξ‖ ≤ C * (v ξ * ‖g.hartleyTransform ξ‖)) :
    ‖f‖ ≤ C * ‖g‖ :=
  f.hasHart.norm_le_ae g.hasHart h

/-! ## Multipliers -/

section

variable {m : R3 → E →L[ℝ] F} {C : ℝ}

theorem HasHartleyTransform.multiplier {f : HartleySpace w E} {φ} (hf : HasHartleyTransform f φ)
    (hm : AEStronglyMeasurable m volume)
    (hb : ∀ᵐ ξ ∂volume, v ξ * ‖m ξ‖ ≤ C * w ξ) :
    HasHartleyTransform (multiplier v m f) (fun ξ => m ξ (φ ξ)) := by
  -- On weighted coefficients this is plain multiplication by (v/w) • m.
  let n := fun ξ => (v ξ / w ξ) • m ξ
  have hn : AEStronglyMeasurable n volume :=
    (v.continuous.div w.continuous (fun ξ => (w.pos ξ).ne')).aestronglyMeasurable.smul hm
  have hn' : ∀ᵐ ξ ∂volume, ‖n ξ‖ ≤ C := by
    filter_upwards [hb] with ξ hb
    unfold n
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (v.pos ξ).le (w.pos ξ).le),
        div_mul_eq_mul_div]
    exact (div_le_iff₀ (w.pos ξ)).mpr hb
  obtain ⟨L, hL⟩ := symbolL2 hn hn'
  refine realizeFrom (HartleySpace.multiplier (w := w) v m) rfl (liftCoeff w v L) ?_ hf
  intro f φ hf
  apply hart_iff_coeff.mpr
  rw [liftCoeff_coeff]
  refine (hL f.coeff).trans ?_
  filter_upwards [hf.coeff] with ξ e
  rw [e]
  unfold n
  rw [_root_.smul_apply, map_smul, smul_smul,
      div_mul_cancel₀ _ (w.pos ξ).ne']

theorem norm_multiplier_le
    (hm : AEStronglyMeasurable m volume) (hC : 0 ≤ C)
    (hb : ∀ᵐ ξ ∂volume, v ξ * ‖m ξ‖ ≤ C * w ξ) :
    ‖multiplier (w := w) v m‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f =>
    (f.hasHart.multiplier hm hb).norm_le_ae f.hasHart ?_
  filter_upwards [hb] with ξ hb
  calc
    _ ≤ v ξ * (‖m ξ‖ * ‖f.hartleyTransform ξ‖) :=
      mul_le_mul_of_nonneg_left ((m ξ).le_opNorm _) (v.pos ξ).le
    _ ≤ _ := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

variable {m : R3 → ℝ}

theorem HasHartleyTransform.scalar {f : HartleySpace w E} {φ} (hf : HasHartleyTransform f φ)
    (hm : AEStronglyMeasurable m volume)
    (hb : ∀ᵐ ξ ∂volume, v ξ * |m ξ| ≤ C * w ξ) :
    HasHartleyTransform (scalar v m f) (fun ξ => m ξ • φ ξ) := by
  refine hf.multiplier (m := fun ξ => m ξ • ContinuousLinearMap.id ℝ E)
    (C := C) (hm.smul aestronglyMeasurable_const) ?_
  filter_upwards [hb] with ξ hb
  exact (mul_le_mul_of_nonneg_left (norm_scalar_id _) (v.pos ξ).le).trans hb

end

/-! ## Change of weight -/

theorem HasHartleyTransform.toWeight {f : HartleySpace w E}
    {φ} (hf : HasHartleyTransform f φ) (h : v ≤ w) :
    HasHartleyTransform (toWeight v f) φ := by
  refine (hf.scalar (v := v) (m := fun _ => 1) aestronglyMeasurable_const (C := 1)
    (.of_forall fun ξ => ?_)).congr (fun _ => one_smul ..)
  simpa using Weight.le_def.mp h ξ

theorem hartleyTransform_toWeight (h : v ≤ w) (f : HartleySpace w E) :
    (toWeight v f).hartleyTransform = f.hartleyTransform :=
  Lp.ext (f.hasHart.toWeight h).ae

theorem toL2_toWeight (h : v ≤ w) (f : HartleySpace w E) : (toWeight v f).toL2 = f.toL2 :=
  congrArg hartley (hartleyTransform_toWeight h f)

theorem coe_toWeight (h : v ≤ w) (f : HartleySpace w E) : (toWeight v f : R3 → E) = f :=
  congrArg rep (toL2_toWeight h f)

theorem norm_toWeight_le (h : v ≤ w) (f : HartleySpace w E) : ‖toWeight v f‖ ≤ ‖f‖ := by
  rw [← one_mul ‖f‖]
  refine (f.hasHart.toWeight h).norm_le f.hasHart (fun ξ => ?_)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (Weight.le_def.mp h ξ) (norm_nonneg _)

theorem toWeight_smul (h : v ≤ w) {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) (f : HartleySpace w E) : toWeight v (c • f) = c • toWeight v f := by
  apply hartleyTransform_injective
  rw [hartleyTransform_toWeight h, hartleyTransform_smul,
    hartleyTransform_smul, hartleyTransform_toWeight h]

theorem toWeight_injective (h : v ≤ w) : Function.Injective (toWeight (w := w) (E := E) v) := by
  intro f g e
  apply hartleyTransform_injective
  rw [← hartleyTransform_toWeight h f, ← hartleyTransform_toWeight h g, e]

theorem toWeight_toWeight {u : Weight} (h : u ≤ v) (h' : v ≤ w) (f : HartleySpace w E) :
    toWeight u (toWeight v f) = toWeight u f := by
  apply hartleyTransform_injective
  rw [hartleyTransform_toWeight h, hartleyTransform_toWeight h',
    hartleyTransform_toWeight (h.trans h')]

end HartleySpace
end WeightedSobolev

end

end OAI.Analysis.Fourier
