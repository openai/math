module

public import OAI.Analysis.HeatKernel.Kernel
public import OAI.Analysis.Fourier.WeightedSobolev.JetBounds
public import OAI.Analysis.VectorCalculus.Solenoidal
public import OAI.Analysis.Fourier.WeightedSobolev.Derivative
public import OAI.Analysis.HeatKernel.KernelOperators.Interpolation

/-! # Compatibility with the Sobolev evolution; Lp theory of Leray

To verify the heat formula in Sobolev spaces one can either take the
Fourier transform of the Gaussian, or (as here) use that both solve
the same PDE. For Stokes, we compare the curl and divergence.
-/

open OAI.Analysis.VectorCalculus

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.WeightedSobolev
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus OAI.MeasureTheory.Integral

namespace OAI.Analysis

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal Real

namespace HeatKernel

open RCLike (re)
open scoped FastNormed FastVector FastLp KernelOperators.FastOseen FastSob

namespace KernelOperators
section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {v w : Weight} {s t : ℝ}

theorem hartleySpace_bc {n : ℕ} (hw : n + 2 ≤ w.order) (f : HartleySpace w E) :
    BoundedContDiff n (f : R3 → E) := by
  obtain ⟨_, _, h⟩ := HartleySpace.jetOn_bound E hw
  exact ⟨_, h f⟩

private theorem hartleySpace_transfer (hw : 2 ≤ w.order)
    {F : ℝ → HartleySpace w E} {g : HartleySpace w E}
    (h : HasDerivAt F g t) :
    HasDerivAt (fun s => asLp ⊤ (F s)) (asLp ⊤ g) t := by
  let L := (bcfToLp ℝ).toContinuousLinearMap.comp (HartleySpace.toBoundedContinuous (E := E) (w := w))
  have he (f : HartleySpace w E) : asLp ⊤ f = L f := by
    rw [← funext (HartleySpace.toBoundedContinuous_apply hw f)]
    exact Lp.ext ((asLp_ae f.toBoundedContinuous.memLp_top).trans (bcfToLp_ae ℝ _).symm)
  simp_rw [he]
  exact L.hasFDerivAt.comp_hasDerivAt t h

private theorem shifted_heat (v : Weight) (hs : 0 < s) (ht : 0 < t) (f : HartleySpace w E) :
    heat t (HartleySpace.heat s f) = HartleySpace.heatTo v t (HartleySpace.heat s f) := by
  let u := Weight.polynomial 4
  let hu : 2 ≤ u.order := by decide +revert
  rw [← HartleySpace.heatTo_add ht.le hs.le (fun he => (ht.ne' he).elim) (fun _ => le_rfl),
    HartleySpace.heat_coe_eq v u (add_pos ht hs), HartleySpace.heat_coe_eq w u hs]
  refine representation_shift (fun r => HartleySpace.heatTo u r f)
    (fun _ _ => hartleySpace_bc (by decide +revert) _) ?_ ht hs
  intro r hr
  change 0 < r at hr
  have h : ContDiff ℝ 2 (HartleySpace.heatTo (u.up 2) r f) :=
    HartleySpace.contDiff (k := 2) (by decide +revert) _
  rw [HartleySpace.heat_coe_eq u (u.up 2) hr, ← funext
    (HartleySpace.coordLaplacian_apply (v := u) le_rfl h)]
  exact hartleySpace_transfer hu (HartleySpace.hasDerivAt_heatTo u hr f)

omit [FiniteDimensional ℝ E] in
private theorem eval_heat (ht : 0 < t) (x : R3) :
    Continuous (fun f : HartleySpace w E => heat t f x) := by
  have h : ENNReal.HolderConjugate 2 2 := by infer_instance
  let L := convolutionPointLp (μ := volume) (scale ℝ E) h x (asLp 2 (gaussianKernel t))
  refine (L.continuous.comp HartleySpace.toL2.continuous).congr fun f => ?_
  rw [evolutionOperator_heat.eq ht]
  exact eval_eq _ h ((solution_gaussianKernel _).lp_ae ht) f.toL2_ae x

private theorem eval_hartleySpace_heat (hv : 2 ≤ v.order) (t : ℝ) (x : R3) :
    Continuous (fun f : HartleySpace w E => HartleySpace.heatTo v t f x) :=
  (HartleySpace.eval hv x).continuous.comp (HartleySpace.heatTo v t).continuous

theorem heatTo_eq (v : Weight) (ht : 0 < t) (f : HartleySpace w E) :
    (HartleySpace.heatTo v t f : R3 → E) = heat t f := by
  rw [HartleySpace.heat_coe_eq v (.polynomial 2) ht]
  funext x
  refine tendsto_nhds_unique
    (((eval_hartleySpace_heat (v := .polynomial 2) le_rfl t x).tendsto f).comp
      (HartleySpace.heat_limit f))
    ((((eval_heat ht x).tendsto f).comp (HartleySpace.heat_limit f)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact congrFun (shifted_heat _ hs ht f) x

variable {𝕜 : Type} [RCLike 𝕜]

theorem leray_eq (hw : v.up 1 ≤ w) (f g : HartleySpace w (V 3 𝕜))
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hd : coordDivergence f = 0) (hc : curl f = curl g) :
    HartleySpace.leray g = f := by
  have h : HartleySpace.curl v f = HartleySpace.curl v g :=
    HartleySpace.ext fun x => by rw [HartleySpace.curl_apply hw hf, HartleySpace.curl_apply hw hg, hc]
  have hf' : HartleySpace.leray f = f := (HartleySpace.solenoidal_iff f).mp
    ((solenoidal_iff_coordDivergence hf).mpr hd)
  rw [← sub_eq_zero, ← map_sub, HartleySpace.curl_eq_zero_iff hw, map_sub, hf', sub_eq_zero] at h
  exact h.symm

theorem leray_eq_fn {f : R3 → V 3 𝕜} (hs : MemSob (.polynomial 1) f)
    (g : Sobolev 1 (V 3 𝕜)) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hd : coordDivergence f = 0) (hc : curl f = curl g) :
    (HartleySpace.leray g : R3 → V 3 𝕜) = f := by
  have he := HartleySpace.coe_ofFn hs hf.continuous
  rw [leray_eq (v := .polynomial 0)
    (w := .polynomial 1) le_rfl (HartleySpace.ofFn (.polynomial 1) f) g
    (by rwa [he]) hg (by rwa [he]) (by rwa [he]), he]

theorem stokesTo_eq (v : Weight) (ht : 0 < t) (f : HartleySpace w (Mat 3 3 𝕜)) :
    (HartleySpace.stokesTo v t f : R3 → V 3 𝕜) = stokes (t : 𝕜) f := by
  let u := Weight.polynomial 1
  have hh : (HartleySpace.stokesTo v t f : R3 → V 3 𝕜) = HartleySpace.stokesTo u t f :=
    (f.hasHart.stokesTo ht.le (fun he => (ht.ne' he).elim)).coe_eq
      (f.hasHart.stokesTo ht.le (fun he => (ht.ne' he).elim))
  rw [hh, HartleySpace.stokesTo_eq]
  have hz : 0 < re (t : 𝕜) := by simpa
  let h := HartleySpace.heatTo (u.up 1) t f
  have he : (h : R3 → _) = heat (t : 𝕜) f :=
    (heatTo_eq _ ht f).trans (heat_ofReal ht _).symm
  have hs : ContDiff ℝ ∞ h := he.symm ▸ evolutionOperator_heat.smooth hz one_le_two f.memLp
  let g := HartleySpace.matrixDivergence u h
  have hg : (g : R3 → _) = matrixDivergence h :=
    funext (HartleySpace.matrixDivergence_apply le_rfl (hs.of_le (by decide)))
  have hg' : ContDiff ℝ 1 g := hg.symm ▸ (contDiff_matrixDivergence hs) (by decide)
  have hu : ContDiff ℝ 1 (stokes (t : 𝕜) f) :=
    ((evolutionOperator_stokes 𝕜).smooth hz one_le_two f.memLp).of_le (by decide)
  have hm : MemSob (.polynomial 1) (stokes (t : 𝕜) f) :=
    (HartleySpace.memSob_polynomial_iff (k := 1) (by simpa using hu)).mpr
      (fun is _ => (evolutionOperator_stokes 𝕜).memLp_iteratedPartialDeriv
        hz one_le_two f.memLp le_rfl is)
  refine leray_eq_fn hm g hu hg' (coordDivergence_stokes hz one_le_two f.memLp) ?_
  rw [hg, he]
  exact curl_stokes hz one_le_two f.memLp

end

/-! ## Regularized Leray projection

We will prove the Calderón-Zygmund estimate by first smoothing at
a positive scale. This file provides elementary properties of the
regularized operator, in particular a uniform gradient bound away
from the support — an application of the Stokes kernel bounds.
-/

section

variable {𝕜 : Type} [RCLike 𝕜] {t : ℝ} {v w : Weight}

/-- Insert a vector as the `i`-th column. -/
def put (i : Fin 3) : V 3 𝕜 →L[ℝ] Mat 3 3 𝕜 :=
  (colEmbed 𝕜 i).restrictScalars ℝ

theorem put_eval (i : Fin 3) (a : V 3 𝕜) (x : R3) :
    put i a (ofRealVec 𝕜 x) = x i • a := by
  rw [← algebraMap_smul 𝕜]
  rfl

theorem symbol_put (t : ℝ) (ξ : R3) (i : Fin 3) (a : V 3 𝕜) :
    stokesSymbol 𝕜 t ξ (put i a) =
      (-(2 * π) * ξ i) • heatSymbol t (-ξ) • leraySymbol 𝕜 (-ξ) a := by
  rw [stokesSymbol_apply, put_eval, smul_smul,
    ContinuousLinearMap.map_smul_of_tower, HartleySpace.Leray.neg,
      HartleySpace.Diffusion.neg, smul_comm]

theorem partialDeriv_heat_leray (f : HartleySpace w (V 3 𝕜)) (v : Weight) (ht : 0 < t) (i : Fin 3) :
    HartleySpace.partialDeriv v i (HartleySpace.heatTo (v.up 1) t (HartleySpace.leray f)) =
      HartleySpace.stokesTo v t (HartleySpace.map (put i) f) :=
  ((f.hasHart.leray.heatTo ht.le (fun e => (ht.ne' e).elim)).partialDeriv le_rfl i).eq
    ((f.hasHart.map (put i)).stokesTo ht.le (fun e => (ht.ne' e).elim))
    (fun ξ => (symbol_put t ξ i _).symm)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {f g : R3 → E}

def low (f : R3 → E) : Sobolev 0 E := HartleySpace.ofFn _ f

theorem low_phys (hf : MemLp f 2 volume) : (low f).HasRepresentative f :=
  HartleySpace.ofFn_ae (HartleySpace.mem_polynomial_zero.mpr hf)

theorem low_add (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    low (f + g) = low f + low g :=
  (low_phys (hf.add hg)).eq ((low_phys hf).add (low_phys hg)) (fun _ => rfl)

theorem low_hartleySpace (f : HartleySpace w E) : low f = f.toWeight (.polynomial 0) :=
  (low_phys f.memLp).eq (f.hasPhys.toWeight (Weight.polynomial_le (Nat.zero_le _))) (fun _ => rfl)

end

def regular (t : ℝ) (f : R3 → V 3 𝕜) : R3 → V 3 𝕜 :=
  HartleySpace.heat t (HartleySpace.leray (low f))

theorem regular_to (ht : 0 < t) (f : R3 → V 3 𝕜) (v : Weight) :
    regular t f = (HartleySpace.heatTo v t (HartleySpace.leray (low f)) : R3 → V 3 𝕜) :=
  HartleySpace.heat_coe_eq _ v ht _

theorem regular_hartleySpace (ht : 0 < t) (f : HartleySpace w (V 3 𝕜)) :
    regular t f = (HartleySpace.heat t (HartleySpace.leray f) : R3 → V 3 𝕜) := by
  have hw := Weight.polynomial_le (Nat.zero_le w.order)
  rw [regular, low_hartleySpace, HartleySpace.leray_toWeight hw, HartleySpace.heat_toWeight hw ht.le,
    HartleySpace.coe_toWeight hw]

variable {f g : R3 → V 3 𝕜}

theorem regular_add (ht : 0 < t)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    regular t (f + g) = regular t f + regular t g := by
  simp_rw [fun f => regular_to ht f (.polynomial 2)]
  funext x
  rw [low_add hf hg, map_add, map_add, HartleySpace.add_apply (by simp), Pi.add_apply]

theorem regular_bc (ht : 0 < t) (f : R3 → V 3 𝕜) :
    BoundedContDiff 1 (regular t f) := by
  rw [regular_to ht f (.polynomial 3)]
  exact hartleySpace_bc (by decide) _

theorem integral_sq_sob {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : Sobolev 0 E) :
    ∫ x, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using (HartleySpace.inner_eq_integral f f).symm

theorem regular_bound (ht : 0 < t) (hf : MemLp f 2 volume) :
    ∫ x, ‖regular t f x‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 := by
  rw [regular, integral_sq_sob]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    ((HartleySpace.norm_heat_le ht.le _).trans (HartleySpace.norm_leray_le _)) _).trans_eq ?_
  rw [← integral_sq_sob]
  exact integral_congr_ae ((low_phys hf).ae.mono fun _ he => by simp [he])

theorem regular_partialDeriv (ht : 0 < t) (hf : MemLp f 2 volume) (i : Fin 3) :
    partialDeriv i (regular t f) = stokes (t : 𝕜) (fun x => put i (f x)) := by
  let v := Weight.polynomial 2
  have hs := (regular_bc ht f).contDiff
  rw [regular_to ht f (v.up 1)] at hs ⊢
  rw [← funext (HartleySpace.partialDeriv_apply (v := v) le_rfl i hs),
    partialDeriv_heat_leray _ _ ht, stokesTo_eq _ ht]
  exact (evolutionOperator_stokes 𝕜).congr (by simpa) ((low_phys hf).map _).ae

open Metric

private theorem integral_bound {C r : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ x, ‖f x‖ ≤ C / (r + ‖x‖) ^ 4) :
    ‖∫ x, f x‖ ≤ C * decayCost 3 4 1 / r := by
  have he : Envelope (r ^ 2) 1 4 f C := by
    refine ⟨by positivity, hC, fun x => ?_⟩
    rw [show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num,
      critical_factor (by positivity), Real.sqrt_sq hr.le]
    simpa using h x
  have hD := decayCost_pos 3 4 1
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← integralLpNorm_one]
  refine (he.integralLpNorm_le (by norm_num)).trans_eq ?_
  rw [ENNReal.toReal_one, inv_one, mul_one, sub_self, zero_sub, neg_div,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le, div_eq_mul_inv]

theorem oseen_majorant : ∃ C : ℝ, 0 < C ∧
    ∀ {t r : ℝ}, 0 < t → 0 < r → ∀ y, r ≤ ‖y‖ →
      ‖oseen (t : 𝕜) y‖ ≤ C / (r + ‖y‖) ^ 4 := by
  obtain ⟨C, hC, hb⟩ := norm_iteratedPartialDeriv_oseen_le (𝕜 := 𝕜) [] 1
  refine ⟨C * 2 ^ 4, by positivity, fun {t r} ht hr y hy => ?_⟩
  have h := hb (by simpa) (sector_ofReal (𝕜 := 𝕜) ht.le) y
  simp only [iteratedPartialDeriv_nil, List.length_nil, add_zero, RCLike.ofReal_re] at h
  refine h.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
  gcongr
  linarith only [hy, Real.sqrt_nonneg t]

theorem regular_tail (𝕜 : Type) [RCLike 𝕜] : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {t r M : ℝ}, 0 < t → 0 < r → 0 ≤ M →
    ∀ {f : R3 → V 3 𝕜}, MemLp f 2 volume → (∀ y, ‖f y‖ ≤ M) →
    ∀ a, (∀ y ∈ ball a (2 * r), f y = 0) → ∀ x ∈ ball a r,
      ‖regular t f x - regular t f a‖ ≤ A * M := by
  obtain ⟨C, hC, hb⟩ := oseen_majorant (𝕜 := 𝕜)
  let D := decayCost 3 4 1
  have hD : 0 < D := decayCost_pos ..
  let A := 3 * C * D
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A, hA, ?_⟩
  intro t r M ht hr hM f hf hm a ha x hx
  have grad (z) (hz : z ∈ ball a r) (i) :
      ‖partialDeriv i (regular t f) z‖ ≤ C * M * D / r := by
    rw [regular_partialDeriv ht hf, stokes]
    refine integral_bound hr (by positivity) fun y => ?_
    rcases lt_or_ge ‖y‖ r with hy | hy
    · have hh : z - y ∈ ball a (2 * r) := by
        rw [mem_ball, dist_eq_norm, sub_right_comm, two_mul]
        exact (norm_sub_le ..).trans_lt (add_lt_add (by rwa [← dist_eq_norm]) hy)
      rw [ha _ hh, map_zero, map_zero, norm_zero]
      positivity
    · refine ((oseen (t : 𝕜) y).le_opNorm _).trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul (hb ht hr y hy) ((norm_colEmbed_le i _).trans (hm _))
        (norm_nonneg _) (by positivity)
  have gc (z) (hz : z ∈ ball a r) :
      ‖fderiv ℝ (regular t f) z‖ ≤ A * M / r := by
    refine (norm_clm_le (grad z hz)).trans_eq ?_
    unfold A
    push_cast
    ring
  refine ((convex_ball ..).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (regular_bc ht f).contDiff.differentiable (by decide) z)
    gc (mem_ball_self hr) hx).trans ?_
  rw [← dist_eq_norm, div_mul_eq_mul_div, div_le_iff₀ hr]
  exact mul_le_mul_of_nonneg_left (le_of_lt hx) (mul_nonneg hA hM)

end

/-! ## Leray Lp bound -/

lemma pass_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p M : ℝ≥0∞} (hp : 2 ≤ p) {w : Weight} (f : HartleySpace w E)
    (h : ∀ t : ℝ, 0 < t → MemLp (HartleySpace.heat t f) p volume →
      eLpNorm (HartleySpace.heat t f) p volume ≤ M) :
    eLpNorm f p volume ≤ M := by
  have hc := tendstoInMeasure_of_tendsto_Lp
    ((HartleySpace.toL2.continuous.tendsto f).comp (HartleySpace.heat_limit f))
  have hc' : TendstoInMeasure volume (fun t => (HartleySpace.heat t f : R3 → E)) (𝓝[>] 0) f :=
    hc.congr (fun t => HartleySpace.toL2_ae (HartleySpace.heat t f)) (HartleySpace.toL2_ae f)
  refine eLpNorm_le_of_tendstoInMeasure ?_ hc' (fun _ => (HartleySpace.memLp _).aestronglyMeasurable)
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply h t ht
  rw [HartleySpace.heat, heatTo_eq _ ht]
  exact evolutionOperator_heat.memLp ht one_le_two f.memLp hp

lemma good_regular (𝕜 : Type) [RCLike 𝕜] :
    ∃ A : ℝ, ∀ t : ℝ, 0 < t → Interpolation.Good volume (regular (𝕜 := 𝕜) t) A := by
  obtain ⟨A, -, ha⟩ := regular_tail 𝕜
  refine ⟨A, fun t ht => {
    add := regular_add ht
    cont := fun _ => (regular_bc ht _).contDiff.continuous
    mem := fun _ => HartleySpace.memLp _
    bound := regular_bound ht
    off := ha ht }⟩

end KernelOperators

export KernelOperators (heatTo_eq stokesTo_eq)

open KernelOperators

/-- Leray bound for real or complex fields. Used for instance in Paper I §2 pullbacks. -/
theorem leray_lp (𝕜 : Type) [RCLike 𝕜] {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : Weight} (f : HartleySpace w (V 3 𝕜)),
      eLpNorm (HartleySpace.leray f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  obtain ⟨A, ha⟩ := good_regular 𝕜
  obtain ⟨C, hC, hb⟩ :=
    Interpolation.estimate (volume : Measure R3) (V 3 𝕜) (V 3 𝕜) A hp hp'
  refine ⟨C, hC, fun {w} f => ?_⟩
  by_cases hi : eLpNorm f p volume = ⊤
  · rw [hi, ENNReal.mul_top (by positivity)]
    exact le_top
  refine pass_limit hp (HartleySpace.leray f) (fun t ht => ?_)
  rw [← regular_hartleySpace ht]
  exact hb (ha t ht) f.memLp (lt_top_iff_ne_top.mpr hi)

open HeatKernel in
theorem velocity_description : HartleySpace.VelocityDescription where
  space w := HartleySpace.fourierDescription_real w 3
  representative _ f hw := HartleySpace.toBoundedContinuous_apply hw f
  projector _ f :=
    ⟨(HartleySpace.solenoidal_iff _).mpr (HartleySpace.leray_leray f), fun g hg => by
      rw [HartleySpace.inner_leray_real, (HartleySpace.solenoidal_iff g).mp hg]⟩
  gaussian w f t ht := by
    rcases ht.eq_or_lt with rfl | ht
    · rw [HartleySpace.heat_zero, HeatKernel.heat_zero]
    · exact KernelOperators.heatTo_eq w ht f
  response w f g t hw ht := by
    let q := HartleySpace.heatTo (w.up 1) t (HartleySpace.outer f g)
    have hs : ContDiff ℝ 1 q := HartleySpace.contDiff (k := 1) (by change 3 ≤ w.order + 1; omega) _
    refine ⟨HartleySpace.matrixDivergence w q, ?_, rfl⟩
    rw [funext (HartleySpace.matrixDivergence_apply le_rfl hs), KernelOperators.heatTo_eq _ ht, funext (HartleySpace.outer_apply hw f g)]

end HeatKernel

end

end OAI.Analysis
