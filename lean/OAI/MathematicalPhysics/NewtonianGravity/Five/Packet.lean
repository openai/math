module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Wave
public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

public section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal ComplexConjugate InnerProductSpace Real

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open scoped FastWave OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-! ## Phase factor -/

/-- The unit complex scalar `exp(i t / h)`. -/
@[expose] def cisH (h t : ℝ) : ℂ := Complex.exp (↑(t / h) * Complex.I)

@[simp] theorem cisH_zero (h : ℝ) : cisH h 0 = 1 := by simp [cisH]

theorem cisH_add (h a b : ℝ) : cisH h (a + b) = cisH h a * cisH h b := by
  rw [cisH, cisH, cisH, add_div, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem cisH_neg (h a : ℝ) : cisH h (-a) = conj (cisH h a) := by
  simp [cisH, neg_div, ← Complex.exp_conj]

@[simp] theorem norm_cisH (h a : ℝ) : ‖cisH h a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[fun_prop] theorem continuous_cisH (h : ℝ) : Continuous (cisH h) := by
  unfold cisH
  fun_prop

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ## Dilation -/

section

variable {r : ℝ}

variable (E) in
/-- Normalizer for a packet of spatial scale `r`. -/
@[expose] def dilateScale (r : ℝ) : ℝ := r ^ (-(Module.finrank ℝ E : ℝ) / 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dilateScale_pos (hr : 0 < r) : 0 < dilateScale E r :=
  Real.rpow_pos_of_pos hr _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dilateScale_sq (hr : 0 < r) :
    dilateScale E r ^ 2 = (r ^ Module.finrank ℝ E)⁻¹ := by
  rw [dilateScale, ← Real.rpow_mul_natCast hr.le, Nat.cast_ofNat,
    div_mul_cancel₀ _ two_ne_zero, Real.rpow_neg hr.le, Real.rpow_natCast]

private theorem dilate_mem (hr : 0 < r) (v : Wave E) :
    MemLp (fun y => (dilateScale E r : ℂ) * v (r⁻¹ • y)) 2 := by
  have hm := (v.measurable.comp (measurable_const_smul r⁻¹)).aestronglyMeasurable
    (μ := (volume : Measure E))
  have hu : MemLp (fun y => v (r⁻¹ • y)) 2 :=
    (memLp_two_iff_integrable_sq_norm hm).mpr (v.integrable_sq.comp_smul (inv_ne_zero hr.ne'))
  exact hu.const_mul _

private def dilateFun (hr : 0 < r) (v : Wave E) : Wave E :=
  (dilate_mem hr v).toLp _

private theorem dilateFun_ae (hr : 0 < r) (v : Wave E) :
    dilateFun hr v =ᵐ[volume] fun y => (dilateScale E r : ℂ) * v (r⁻¹ • y) :=
  (dilate_mem hr v).coeFn_toLp

private theorem dilateFun_rep (hr : 0 < r) (v : Wave E) {f : E → ℂ}
    (hf : v =ᵐ[volume] f) :
    dilateFun hr v =ᵐ[volume] fun y => (dilateScale E r : ℂ) * f (r⁻¹ • y) := by
  refine (dilateFun_ae hr v).trans ?_
  filter_upwards [(volume.quasiMeasurePreserving_smul (inv_ne_zero hr.ne')).ae hf]
    with y hy using congrArg _ hy

private def dilateLI (hr : 0 < r) : Wave E →ₗᵢ[ℂ] Wave E where
  toFun := dilateFun hr
  map_add' u v := by
    apply Lp.ext
    refine (dilateFun_rep hr _ (Lp.coeFn_add u v)).trans ?_
    filter_upwards [dilateFun_ae hr u, dilateFun_ae hr v,
      Lp.coeFn_add (dilateFun hr u) (dilateFun hr v)] with y hu hv h
    rw [h, Pi.add_apply, Pi.add_apply, hu, hv, mul_add]
  map_smul' c v := by
    apply Lp.ext
    refine (dilateFun_rep hr _ (Lp.coeFn_smul c v)).trans ?_
    filter_upwards [dilateFun_ae hr v, Lp.coeFn_smul c (dilateFun hr v)] with y hv h
    rw [RingHom.id_apply, h, Pi.smul_apply, Pi.smul_apply, hv, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
  norm_map' v := by
    change ‖dilateFun hr v‖ = _
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      Wave.norm_sq_of_ae _ (dilateFun_ae hr v)]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [integral_const_mul, dilateScale_sq hr,
      volume.integral_comp_inv_smul_of_nonneg (fun y => ‖v y‖ ^ 2) hr.le,
      smul_eq_mul, ← v.norm_sq, inv_mul_cancel_left₀ (pow_ne_zero _ hr.ne')]

private theorem dilateLI_surj (hr : 0 < r) :
    Function.Surjective (dilateLI hr (E := E)) := by
  intro v
  refine ⟨dilateFun (inv_pos.mpr hr) v, Lp.ext ?_⟩
  refine (dilateFun_rep hr _ (dilateFun_ae (inv_pos.mpr hr) v)).trans ?_
  have hi : dilateScale E r⁻¹ = (dilateScale E r)⁻¹ := Real.inv_rpow hr.le _
  have hn : (dilateScale E r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dilateScale_pos hr).ne'
  filter_upwards with y
  rw [inv_inv, smul_inv_smul₀ hr.ne', hi, Complex.ofReal_inv, mul_inv_cancel_left₀ hn]

/-- Unitary dilation at scale `r` (identity at nonpositive `r`). -/
def dilate (r : ℝ) : Wave E ≃ₗᵢ[ℂ] Wave E :=
  if hr : 0 < r then LinearIsometryEquiv.ofSurjective (dilateLI hr) (dilateLI_surj hr)
  else LinearIsometryEquiv.refl _ _

theorem dilate_rep (hr : 0 < r) (v : Wave E) {f : E → ℂ} (hf : v =ᵐ[volume] f) :
    dilate r v =ᵐ[volume] fun y => (dilateScale E r : ℂ) * f (r⁻¹ • y) := by
  rw [dilate, dite_eq_left hr]
  exact dilateFun_rep hr v hf

theorem dilate_ae (hr : 0 < r) (v : Wave E) :
    dilate r v =ᵐ[volume] fun y => (dilateScale E r : ℂ) * v (r⁻¹ • y) :=
  dilate_rep hr v .rfl

end

/-! ## Semiclassical Fourier transform -/

section

open scoped FourierTransform

variable (E) in
/-- Fourier normalization at `h`. -/
@[expose] def fourierScale (h : ℝ) := dilateScale E (2 * π * h)

/-- h-Fourier transform; we use it at positive h. -/
def fourierH (h : ℝ) : Wave E ≃ₗᵢ[ℂ] Wave E :=
  (Lp.fourierTransformₗᵢ E ℂ).trans (dilate (2 * π * h))

theorem fourierH_apply (h : ℝ) (v : Wave E) :
    fourierH h v = dilate (2 * π * h) (𝓕 v) := by rfl

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem fourier_test (v : Lp H 2 (volume : Measure E)) {f : E → H}
    (hf : v =ᵐ[volume] f)
    (hi : Integrable f) (g : SchwartzMap E ℂ) :
    ∫ x, g x • (𝓕 v) x = ∫ x, g x • (𝓕 f) x := by
  rw [← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  calc
    _ = ∫ x, 𝓕 g x • f x := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx using congrArg _ hx
    _ = _ := by
      simpa only [flip_innerₗ] using!
        VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
          Real.continuous_fourierChar continuous_inner g.integrable hi

/-- Plancherel and classical transforms agree. -/
theorem fourier_rep (v : Lp H 2 (volume : Measure E)) {f : E → H}
    (hf : v =ᵐ[volume] f)
    (hi : Integrable f) : (𝓕 v : Lp H 2 (volume : Measure E)) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (𝓕 v)).locallyIntegrable one_le_two)
    hc.locallyIntegrable
  intro g hs hk
  have hcg : HasCompactSupport (Complex.ofRealCLM ∘ g) := hk.comp_left rfl
  simpa only [HasCompactSupport.toSchwartzMap_toFun, Function.comp_apply,
    Complex.ofRealCLM_apply, Complex.coe_smul] using
    fourier_test v hf hi (hcg.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hs))

theorem fourierH_rep {h : ℝ} (hh : 0 < h) (v : Wave E) {f : E → ℂ}
    (hf : v =ᵐ[volume] f) (hi : Integrable f) :
    fourierH h v =ᵐ[volume] fun p =>
      (fourierScale E h : ℂ) * ∫ y, cisH h (-⟪p, y⟫_ℝ) * f y := by
  have hr : 0 < 2 * π * h := mul_pos (mul_pos zero_lt_two Real.pi_pos) hh
  rw [fourierH_apply]
  refine (dilate_rep hr _ (fourier_rep v hf hi)).trans ?_
  filter_upwards with p
  rw [Real.fourier_eq', fourierScale]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have he : -2 * π * ⟪y, (2 * π * h)⁻¹ • p⟫_ℝ = -⟪p, y⟫_ℝ / h := by
    rw [real_inner_smul_right, real_inner_comm]
    field_simp
  rw [he, smul_eq_mul, cisH]

end

namespace Packet

/-! ## Translation and modulation -/

/-- Translation. -/
def translate (x : E) : Wave E →ₗᵢ[ℂ] Wave E :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_sub_right volume x)

theorem translate_ae (x : E) (v : Wave E) :
    translate x v =ᵐ[volume] fun y => v (y - x) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_sub_right volume x)

theorem translate_rep (x : E) (v : Wave E) {f : E → ℂ} (hf : v =ᵐ[volume] f) :
    translate x v =ᵐ[volume] fun y => f (y - x) :=
  (translate_ae x v).trans ((measurePreserving_sub_right volume x).quasiMeasurePreserving.ae hf)

variable {ι : Type*} {l : Filter ι}

theorem tendsto_translate {x : ι → E} {x₀ : E} {v : ι → Wave E} {v₀ : Wave E}
    (hx : Tendsto x l (𝓝 x₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i => translate (x i) (v i)) l (𝓝 (translate x₀ v₀)) := by
  let T (x : E) : C(E, E) := ⟨fun y => y - x, continuous_id.sub continuous_const⟩
  have hT : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.sub continuous_fst)
  exact hv.compMeasurePreservingLp ((hT.tendsto _).comp hx)
    (fun i => measurePreserving_sub_right volume (x i)) (measurePreserving_sub_right volume x₀)
    ENNReal.ofNat_ne_top

private theorem modulate_mem (h : ℝ) (p : E) :
    MemLp (fun y => cisH h ⟪p, y⟫_ℝ) ∞ := by
  exact memLp_top_of_bound (by fun_prop) 1 (.of_forall fun y => (norm_cisH ..).le)

/-- Modulation. -/
def modulate (h : ℝ) (p : E) : Wave E →ₗᵢ[ℂ] Wave E where
  toLinearMap := (mult fun y => cisH h ⟪p, y⟫_ℝ).toLinearMap
  norm_map' v := by
    change ‖mult _ v‖ = ‖v‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_mult_sq (modulate_mem h p),
      v.norm_sq]
    simp only [norm_cisH, one_pow, one_mul]

theorem modulate_ae (h : ℝ) (p : E) (v : Wave E) :
    modulate h p v =ᵐ[volume] fun y => cisH h ⟪p, y⟫_ℝ * v y :=
  mult_ae (modulate_mem h p) v

theorem modulate_rep (h : ℝ) (p : E) (v : Wave E) {f : E → ℂ} (hf : v =ᵐ[volume] f) :
    modulate h p v =ᵐ[volume] fun y => cisH h ⟪p, y⟫_ℝ * f y := by
  filter_upwards [modulate_ae h p v, hf] with y hy hf
  rw [hy, hf]

private theorem continuous_modulate (h : ℝ) :
    Continuous (fun z : E × Wave E => modulate h z.1 z.2) := by
  refine continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun p => (modulate h p).isometry.lipschitzWith) ?_
  intro v
  apply continuous_iff_continuousAt.mpr
  intro p
  exact tendsto_mult (modulate_mem h p) (.of_forall (modulate_mem h))
    (.of_forall fun _ => .of_forall fun _ => (norm_cisH ..).le)
    (.of_forall fun y => (show Continuous (fun q => cisH h ⟪q, y⟫_ℝ) by fun_prop).tendsto p) v

variable {h : ℝ}

private theorem wave_induction {P : Wave E → Prop} (v : Wave E) (hp : IsClosed {v | P v})
    (ih : ∀ f : SchwartzMap E ℂ, P (f.toLp 2 volume)) : P v :=
  DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    v hp ih

theorem fourierH_modulate (hh : 0 < h) (p : E) (v : Wave E) :
    fourierH h (modulate h p v) = translate p (fourierH h v) := by
  induction v using wave_induction with
  | hp =>
    exact isClosed_eq ((fourierH h).continuous.comp (modulate h p).continuous)
      ((translate p).continuous.comp (fourierH h).continuous)
  | ih f =>
    have hf := f.coeFn_toLp 2 volume
    apply Lp.ext
    refine (fourierH_rep hh _ (modulate_rep h p _ hf)
      (f.integrable.bdd_mul (modulate_mem h p).aestronglyMeasurable
        (.of_forall fun _ => (norm_cisH ..).le))).trans ?_
    refine EventuallyEq.trans ?_
      (translate_rep p _ (fourierH_rep hh _ hf f.integrable)).symm
    filter_upwards with ξ
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    rw [← mul_assoc, ← cisH_add, inner_sub_left, neg_sub', sub_neg_eq_add]

theorem fourierH_translate (hh : 0 < h) (x : E) (v : Wave E) :
    fourierH h (translate x v) = modulate h (-x) (fourierH h v) := by
  induction v using wave_induction with
  | hp =>
    exact isClosed_eq ((fourierH h).continuous.comp (translate x).continuous)
      ((modulate h (-x)).continuous.comp (fourierH h).continuous)
  | ih f =>
    have hf := f.coeFn_toLp 2 volume
    apply Lp.ext
    refine (fourierH_rep hh _ (translate_rep x _ hf)
      (f.integrable.comp_sub_right x)).trans ?_
    refine EventuallyEq.trans ?_
      (modulate_rep h (-x) _ (fourierH_rep hh _ hf f.integrable)).symm
    filter_upwards with ξ
    rw [mul_left_comm (cisH ..)]
    congr 1
    rw [← integral_const_mul, ← integral_add_right_eq_self _ x]
    apply integral_congr_ae
    filter_upwards with y
    rw [add_sub_cancel_right, ← mul_assoc, ← cisH_add, inner_add_right, inner_neg_left,
      real_inner_comm x, neg_add_rev]

/-! ## Packets and amplitudes -/

/-- Packet centered at `(x, p)`: `exp(i⟪p, y−x⟫/h) w(y−x)`. -/
@[expose] def packet (h : ℝ) (w : Wave E) (z : E × E) : Wave E :=
  translate z.1 (modulate h z.2 w)

@[simp] theorem norm_packet (h : ℝ) (w : Wave E) (z : E × E) :
    ‖packet h w z‖ = ‖w‖ := by simp only [packet, LinearIsometry.norm_map]

theorem packet_rep (h : ℝ) (w : Wave E) (x p : E) {f : E → ℂ}
    (hf : w =ᵐ[volume] f) :
    packet h w (x, p) =ᵐ[volume] fun y => cisH h ⟪p, y - x⟫_ℝ * f (y - x) :=
  translate_rep x _ (modulate_rep h p w hf)

theorem packet_ae (h : ℝ) (w : Wave E) (x p : E) :
    packet h w (x, p) =ᵐ[volume] fun y => cisH h ⟪p, y - x⟫_ℝ * w (y - x) :=
  packet_rep h w x p .rfl

theorem tendsto_packet (h : ℝ) {w : ι → Wave E} {w₀ : Wave E} {z : ι → E × E} {z₀ : E × E}
    (hw : Tendsto w l (𝓝 w₀)) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => packet h (w i) (z i)) l (𝓝 (packet h w₀ z₀)) := by
  unfold packet
  refine tendsto_translate hz.fst_nhds ?_
  have ht := ((continuous_modulate h).tendsto (z₀.2, w₀)).comp (hz.snd_nhds.prodMk_nhds hw)
  simpa only [Function.comp_def] using ht

theorem fourierH_packet (hh : 0 < h) (w : Wave E) (x p : E) :
    fourierH h (packet h w (x, p)) =
      cisH h (-⟪x, p⟫_ℝ) • packet h (fourierH h w) (p, -x) := by
  rw [packet, fourierH_translate hh, fourierH_modulate hh]
  dsimp only
  apply Lp.ext
  filter_upwards [modulate_rep h (-x) _ (translate_ae p (fourierH h w)),
    Lp.coeFn_smul (cisH h (-⟪x, p⟫_ℝ)) (packet h (fourierH h w) (p, -x)),
    packet_ae h (fourierH h w) p (-x)] with y hy hsm hpkt
  rw [hy, hsm, Pi.smul_apply, hpkt, smul_eq_mul, ← mul_assoc, ← cisH_add,
    inner_sub_right, inner_neg_left _ p]
  congr 2
  abel

/-- Packet transform amplitude, normalized for unweighted phase volume:
compared with `T` of §2, includes the factor `(2πh)^(-dim/2)`. -/
@[expose] def amp (h : ℝ) (w v : Wave E) (z : E × E) : ℂ :=
  fourierScale E h * ⟪packet h w z, v⟫_ℂ

theorem tendsto_amp (h : ℝ) {w v : ι → Wave E} {w₀ v₀ : Wave E}
    {z : ι → E × E} {z₀ : E × E} (hw : Tendsto w l (𝓝 w₀)) (hv : Tendsto v l (𝓝 v₀))
    (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => amp h (w i) (v i) (z i)) l (𝓝 (amp h w₀ v₀ z₀)) := by
  unfold amp
  exact ((tendsto_packet h hw hz).inner hv).const_mul _

@[fun_prop] theorem continuous_amp (h : ℝ) (w v : Wave E) : Continuous (amp h w v) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_amp h tendsto_const_nhds tendsto_const_nhds
    (show Tendsto (fun z => z) _ _ from tendsto_id)

theorem amp_fourier (hh : 0 < h) (w v : Wave E) (x p : E) :
    amp h w v (x, p) = cisH h ⟪x, p⟫_ℝ * amp h (fourierH h w) (fourierH h v) (p, -x) := by
  rw [amp, ← LinearIsometryEquiv.inner_map_map (fourierH h), fourierH_packet hh,
    inner_smul_left, cisH_neg, starRingEnd_self_apply, amp, mul_left_comm]

theorem amp_eq (h : ℝ) (w v : Wave E) (x p : E) :
    amp h w v (x, p) = cisH h ⟪p, x⟫_ℝ *
      ((fourierScale E h : ℂ) * ∫ y, cisH h (-⟪p, y⟫_ℝ) * (conj (w (y - x)) * v y)) := by
  rw [amp, Wave.inner_eq, mul_left_comm (cisH ..)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [packet_ae h w x p] with y hy
  rw [hy, map_mul, mul_assoc, ← cisH_neg, inner_sub_right, neg_sub,
    sub_eq_add_neg, cisH_add, mul_assoc]

theorem amp_eq_shift (h : ℝ) (w v : Wave E) (x p : E) :
    amp h w v (x, p) = (fourierScale E h : ℂ) *
      ∫ y, cisH h (-⟪p, y⟫_ℝ) * (conj (w y) * v (x + y)) := by
  rw [amp_eq, mul_left_comm]
  congr 1
  rw [← integral_const_mul, ← integral_add_left_eq_self _ x]
  apply integral_congr_ae
  filter_upwards with y
  rw [add_sub_cancel_left, ← mul_assoc, ← cisH_add, inner_add_right, neg_add,
    add_neg_cancel_left]

/-!
## Squared amplitudes

As in §2 we use Plancherel at fixed position; the input is multiplied by
the conjugate translated window. For arbitrary L² windows, this localized
input still lies in L² for almost every position. Both its squared norm and
the position marginal density are given by a convolution.
-/

/-- Convolution with the (reflected) squared window. -/
@[expose] def posDensity (w v : Wave E) (x : E) : ℝ :=
  ∫ y, ‖w (y - x)‖ ^ 2 * ‖v y‖ ^ 2

private theorem int_kernel_y (w v : Wave E) (y : E) :
    (∫ x, ‖w (y - x)‖ ^ 2 * ‖v y‖ ^ 2) = ‖w‖ ^ 2 * ‖v y‖ ^ 2 := by
  rw [integral_mul_const, integral_sub_left_eq_self (fun z => ‖w z‖ ^ 2), ← w.norm_sq]

private theorem integrable_kernel (w v : Wave E) :
    Integrable (fun z : E × E => ‖w (z.2 - z.1)‖ ^ 2 * ‖v z.2‖ ^ 2) (volume.prod volume) := by
  simpa only [Function.comp_def, neg_sub] using
    (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable
      (w.integrable_sq.comp_neg.mul_prod v.integrable_sq)

private theorem integrable_loc (w v : Wave E) (x : E) :
    Integrable (fun y => conj (w (y - x)) * v y) :=
  ((Lp.memLp w).comp_measurePreserving (measurePreserving_sub_right volume x)).star.integrable_mul
    (Lp.memLp v)

theorem ae_memLp_localized (w v : Wave E) :
    ∀ᵐ x ∂volume, MemLp (fun y => conj (w (y - x)) * v y) 2 := by
  filter_upwards [(integrable_kernel w v).prod_right_ae] with x hx
  rw [memLp_two_iff_integrable_sq_norm]
  · simp only [norm_mul, RCLike.norm_conj, mul_pow]
    exact hx
  · exact (integrable_loc w v x).1

theorem integrable_posDensity (w v : Wave E) : Integrable (posDensity w v) :=
  (integrable_kernel w v).integral_prod_left

theorem integral_posDensity (w v : Wave E) :
    (∫ x, posDensity w v x) = ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
  unfold posDensity
  rw [integral_integral_swap]
  · simp_rw [int_kernel_y]
    rw [integral_const_mul, ← v.norm_sq]
  · exact integrable_kernel w v

section

variable {w v u : Wave E} {x : E}

theorem norm_sq_localized (hu : u =ᵐ[volume] fun y => conj (w (y - x)) * v y) :
    ‖u‖ ^ 2 = posDensity w v x := by
  rw [u.norm_sq_of_ae hu]
  simp only [norm_mul, RCLike.norm_conj, mul_pow, posDensity]

theorem norm_amp_fiber (hh : 0 < h) (hu : u =ᵐ[volume] fun y => conj (w (y - x)) * v y) :
    ∀ᵐ p ∂volume, ‖amp h w v (x, p)‖ = ‖fourierH h u p‖ := by
  filter_upwards [fourierH_rep hh u hu (integrable_loc w v x)] with p hp
  rw [amp_eq, norm_mul, norm_cisH, one_mul, hp]

end

/-- Position marginal identity, by Plancherel. -/
theorem pos_marginal (hh : 0 < h) (w v : Wave E) :
    ∀ᵐ x ∂volume, Integrable (fun p => ‖amp h w v (x, p)‖ ^ 2) ∧
      (∫ p, ‖amp h w v (x, p)‖ ^ 2) = posDensity w v x := by
  filter_upwards [ae_memLp_localized w v] with x hx
  let u : Wave E := hx.toLp _
  have e : (fun p => ‖amp h w v (x, p)‖ ^ 2) =ᵐ[volume] fun p => ‖fourierH h u p‖ ^ 2 := by
    filter_upwards [norm_amp_fiber (u := u) hh hx.coeFn_toLp] with p hp
    rw [hp]
  refine ⟨(Wave.integrable_sq (fourierH h u)).congr e.symm, ?_⟩
  rw [integral_congr_ae e, ← Wave.norm_sq, LinearIsometryEquiv.norm_map]
  exact norm_sq_localized hx.coeFn_toLp

theorem integrable_sq_amp (hh : 0 < h) (w v : Wave E) :
    Integrable (fun z => ‖amp h w v z‖ ^ 2) := by
  rw [Measure.volume_eq_prod, integrable_prod_iff]
  · have ha := pos_marginal hh w v
    refine ⟨ha.mono (fun _ => And.left), (integrable_posDensity w v).congr ?_⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact ha.mono fun _ hx => hx.2.symm
  · exact ((continuous_amp ..).norm.pow 2).aestronglyMeasurable

theorem integral_sq_amp (hh : 0 < h) (w v : Wave E) :
    (∫ z, ‖amp h w v z‖ ^ 2) = ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [Measure.volume_eq_prod, integral_prod, ← integral_posDensity]
  · exact integral_congr_ae ((pos_marginal hh w v).mono fun _ => And.right)
  · exact integrable_sq_amp hh w v

/-! ## The packet transform on L² -/

theorem memLp_amp (hh : 0 < h) (w v : Wave E) : MemLp (amp h w v) 2 :=
  (memLp_two_iff_integrable_sq_norm (continuous_amp ..).aestronglyMeasurable).mpr
    (integrable_sq_amp hh w v)

private def transformLinear (hh : 0 < h) (w : Wave E) :
    Wave E →ₗ[ℂ] Wave (E × E) where
  toFun v := (memLp_amp hh w v).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards with z
    simp only [amp, inner_add_right, Pi.add_apply, mul_add]
  map_smul' c v := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards with z
    rw [amp, Pi.smul_apply, amp, inner_smul_right, mul_left_comm, smul_eq_mul]

private theorem norm_transformLinear (hh : 0 < h) (w v : Wave E) :
    ‖transformLinear hh w v‖ = ‖w‖ * ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    Wave.norm_sq_of_ae (transformLinear hh w v) (memLp_amp hh w v).coeFn_toLp,
    integral_sq_amp hh, mul_pow]

private def transformPos (hh : 0 < h) (w : Wave E) :
    Wave E →L[ℂ] Wave (E × E) :=
  (transformLinear hh w).mkContinuous ‖w‖ fun v => (norm_transformLinear hh w v).le

/-- L² packet transform with window `w`. As with the Gaussian, for nonpositive `h`
we use parameter 1. -/
def transform (h : ℝ) (w : Wave E) : Wave E →L[ℂ] Wave (E × E) :=
  if hh : 0 < h then transformPos hh w else transformPos zero_lt_one w

theorem transform_ae (hh : 0 < h) (w v : Wave E) :
    transform h w v =ᵐ[volume] amp h w v := by
  rw [transform, dite_eq_left hh]
  exact (memLp_amp hh w v).coeFn_toLp

theorem norm_transform (h : ℝ) (w v : Wave E) :
    ‖transform h w v‖ = ‖w‖ * ‖v‖ := by
  unfold transform
  split
  · exact norm_transformLinear ‹_› w v
  · exact norm_transformLinear zero_lt_one w v

theorem transform_window_sub (hh : 0 < h) (w v u : Wave E) :
    transform h (w - v) u = transform h w u - transform h v u := by
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm
  filter_upwards [transform_ae hh w u, transform_ae hh v u, transform_ae hh (w - v) u]
    with z hw hv h
  rw [Pi.sub_apply, hw, hv, h]
  simp only [amp, packet, map_sub, inner_sub_left, mul_sub]

/-! ## Window concentration at chosen scales -/

@[expose] def tail (w : Wave E) (r : ℝ) : Wave E := onSet {x | r < ‖x‖} w

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem tailSet_meas (r : ℝ) : MeasurableSet {x : E | r < ‖x‖} :=
  (isOpen_lt continuous_const continuous_norm).measurableSet

theorem tail_mono (w : Wave E) {r s : ℝ} (hle : r ≤ s) : ‖tail w s‖ ≤ ‖tail w r‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), tail, tail,
    norm_onSet_sq (tailSet_meas _), norm_onSet_sq (tailSet_meas _)]
  exact measureReal_mono (fun _ hx => hle.trans_lt hx)

private theorem outside {t : Filter ℝ} [t.IsCountablyGenerated] {s : ℝ → Set E}
    (hs : ∀ r, MeasurableSet (s r)) (he : ∀ x, ∀ᶠ r in t, x ∉ s r) (v : Wave E) :
    Tendsto (fun r => onSet (s r) v) t (𝓝 0) := by
  refine Wave.tendsto_zero _ (.of_forall fun r => onSet_ae (hs r) v) (Lp.memLp v).norm
    (.of_forall fun _ => .of_forall (norm_indicator_le_norm_self _)) ?_
  refine .of_forall fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [he x] with r hr using (Set.indicator_of_notMem hr _).symm

theorem tail_zero (v : Wave E) : Tendsto (tail v) atTop (𝓝 0) :=
  outside tailSet_meas (fun x => (eventually_ge_atTop ‖x‖).mono fun _ h => h.not_gt) v

/-- Sufficient localization of a window at tolerance `δ`, scales `S` and `P`. -/
structure Good (h S P δ : ℝ) (w : Wave E) : Prop where
  norm : ‖w‖ = 1
  pos : ‖tail w (δ * S)‖ ≤ δ
  mom : ‖tail (fourierH h w) (δ * P)‖ ≤ δ

/-- A window family increasingly concentrated at zero at both scales. -/
structure Suitable (l : Filter ι) (h S P : ι → ℝ) (w : ι → Wave E) : Prop where
  hh : ∀ᶠ i in l, 0 < h i ∧ 0 < S i ∧ 0 < P i
  good (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in l, Good (h i) (S i) (P i) δ (w i)

/-! ## The Gaussian window

For the standard Gaussian, both position and momentum concentration are immediate
from dilation covariance (we needn't use the explicit Gaussian Fourier integral). -/

/-- Standard position-space window function. -/
@[expose] def gaussianFn (h : ℝ) (y : E) : ℂ :=
  (((π * h) ^ (-(Module.finrank ℝ E : ℝ) / 4) * Real.exp (-‖y‖ ^ 2 / (2 * h)) : ℝ) : ℂ)

private theorem gaussianFn_integral (hh : 0 < h) :
    ∫ y : E, ‖gaussianFn h y‖ ^ 2 = (1 : ℝ) := by
  let d := (Module.finrank ℝ E : ℝ)
  have hp := mul_pos Real.pi_pos hh
  calc
    _ = ∫ y : E, (π * h) ^ (-(d / 2)) * Real.exp (-h⁻¹ * ‖y‖ ^ 2) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [gaussianFn, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        ← Real.exp_nat_mul, ← Real.rpow_mul_natCast hp.le, Nat.cast_ofNat]
      simp only [d]
      ring_nf
    _ = _ := by
      rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (inv_pos.mpr hh),
        div_inv_eq_mul, Real.rpow_neg hp.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hp _).ne']

private theorem gaussianFn_mem (hh : 0 < h) : MemLp (gaussianFn (E := E) h) 2 := by
  rw [memLp_two_iff_integrable_sq_norm]
  · by_contra hn
    have hz := integral_undef hn
    rw [gaussianFn_integral hh] at hz
    exact one_ne_zero hz
  · unfold gaussianFn
    apply Continuous.aestronglyMeasurable
    fun_prop

private def gaussianPos (hh : 0 < h) : Wave E :=
  (gaussianFn_mem hh).toLp _

private theorem norm_gaussianPos (hh : 0 < h) : ‖(gaussianPos hh : Wave E)‖ = 1 := by
  have hf : gaussianPos hh =ᵐ[volume] gaussianFn (E := E) h :=
    (gaussianFn_mem hh).coeFn_toLp
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Wave.norm_sq_of_ae _ hf,
    gaussianFn_integral hh]

/-- Gaussian window, taking the parameter 1 instead for nonpositive `h`. -/
def gaussian (h : ℝ) : Wave E :=
  if hh : 0 < h then gaussianPos hh else gaussianPos zero_lt_one

@[simp] theorem norm_gaussian (h : ℝ) : ‖(gaussian h : Wave E)‖ = 1 := by
  unfold gaussian
  split <;> exact norm_gaussianPos _

theorem gaussian_ae (hh : 0 < h) : gaussian h =ᵐ[volume] gaussianFn (E := E) h := by
  rw [gaussian, dite_eq_left hh]
  exact (gaussianFn_mem hh).coeFn_toLp

variable {δ : ℝ}

/-- Change of variables by a positive homothety. -/
theorem integral_scale {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [(volume : Measure X).IsAddHaarMeasure]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℝ} (hr : 0 < r) (a : X → Y) :
    (∫ x, a x) = r ^ Module.finrank ℝ X • ∫ x, a (r • x) := by
  rw [volume.integral_comp_smul_of_nonneg a r (hR := hr.le),
    smul_inv_smul₀ (pow_ne_zero _ hr.ne')]

theorem gaussian_dilate (hh : 0 < h) :
    (gaussian h : Wave E) = dilate (√h) (gaussian 1) := by
  have hr := Real.sqrt_pos.mpr hh
  apply Lp.ext
  refine (gaussian_ae hh).trans (EventuallyEq.trans ?_
    (dilate_rep hr _ (gaussian_ae zero_lt_one)).symm)
  have hs : dilateScale E (√h) = h ^ (-(Module.finrank ℝ E : ℝ) / 4) := by
    rw [dilateScale, Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
    congr 1; ring
  filter_upwards with y
  have he : -‖(√h)⁻¹ • y‖ ^ 2 / (2 * 1) = -‖y‖ ^ 2 / (2 * h) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow, inv_pow,
      Real.sq_sqrt hh.le]
    ring
  rw [gaussianFn, gaussianFn, he, mul_one, hs, ← Complex.ofReal_mul,
    Real.mul_rpow Real.pi_pos.le hh.le, mul_comm (π ^ _), mul_assoc]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fourierScale_sqrt (hh : 0 < h) :
    fourierScale E h * (√h) ^ Module.finrank ℝ E = fourierScale E 1 := by
  have hs : h ^ (-(Module.finrank ℝ E : ℝ) / 2) = ((√h) ^ Module.finrank ℝ E)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hh.le, ← Real.rpow_neg hh.le]
    congr 1; ring
  rw [fourierScale, fourierScale, dilateScale, dilateScale,
    Real.mul_rpow (mul_nonneg zero_le_two Real.pi_pos.le) hh.le, hs, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (Real.sqrt_pos.mpr hh).ne'), mul_one, mul_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cisH_sqrt (h : ℝ) (p y : E) :
    cisH h ⟪p, √h • y⟫_ℝ = cisH 1 ⟪(√h)⁻¹ • p, y⟫_ℝ := by
  rw [cisH, cisH, div_one, real_inner_smul_left, real_inner_smul_right,
    mul_div_right_comm, Real.sqrt_div_self]

theorem fourier_dilate (hh : 0 < h) (v : Wave E) :
    fourierH h (dilate (√h) v) = dilate (√h) (fourierH 1 v) := by
  induction v using wave_induction with
  | hp =>
    exact isClosed_eq ((fourierH h).continuous.comp (dilate _).continuous)
      ((dilate _).continuous.comp (fourierH 1).continuous)
  | ih a =>
    have ha := a.coeFn_toLp 2 volume
    have hr := Real.sqrt_pos.mpr hh
    apply Lp.ext
    refine (fourierH_rep hh _ (dilate_rep hr _ ha)
      ((a.integrable.comp_smul (inv_ne_zero hr.ne')).const_mul _)).trans ?_
    refine EventuallyEq.trans ?_
      (dilate_rep hr _ (fourierH_rep zero_lt_one _ ha a.integrable)).symm
    filter_upwards with p
    rw [integral_scale hr, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      fourierScale_sqrt hh, mul_left_comm (dilateScale E (√h) : ℂ)]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [inv_smul_smul₀ hr.ne', cisH_neg, cisH_sqrt h, cisH_neg, mul_left_comm]

local notation "lim0" => 𝓝[>] (0 : ℝ)

theorem eventual_pos : ∀ᶠ h in lim0, 0 < h := self_mem_nhdsWithin

theorem tendsto_sqrt_h : Tendsto Real.sqrt lim0 (𝓝 0) := by
  have ht := (Real.continuous_sqrt.tendsto 0).mono_left (show lim0 ≤ _ from nhdsWithin_le_nhds)
  rwa [Real.sqrt_zero] at ht

private theorem onSet_dilate {s : Set E} (hs : MeasurableSet s)
    {r : ℝ} (hr : 0 < r) (v : Wave E) :
    onSet s (dilate r v) = dilate r (onSet ((r • ·) ⁻¹' s) v) := by
  apply Lp.ext
  refine (onSet_ae hs _).trans (EventuallyEq.trans ?_
    (dilate_rep hr _ (onSet_ae (measurable_const_smul r hs) v)).symm)
  filter_upwards [dilate_ae hr v] with x hx
  by_cases h : x ∈ s <;> simp only [Set.indicator, Set.mem_preimage, smul_inv_smul₀ hr.ne',
    h, ↓reduceIte, hx, mul_zero]

private theorem tail_dilate (hδ : 0 < δ) (v : Wave E) :
    ∀ᶠ h in lim0, ‖tail (dilate (√h) v) δ‖ ≤ δ := by
  let s h := (√h • ·) ⁻¹' {x : E | δ < ‖x‖}
  have ht : Tendsto (fun h => onSet (s h) v) lim0 (𝓝 0) := by
    refine outside (fun h => measurable_const_smul _ (tailSet_meas δ)) ?_ v
    intro x
    have ht := (tendsto_sqrt_h.smul_const x).norm
    rw [zero_smul, norm_zero] at ht
    exact (ht.eventually (ge_mem_nhds hδ)).mono fun _ hx => not_lt.mpr hx
  rw [tendsto_zero_iff_norm_tendsto_zero] at ht
  filter_upwards [eventual_pos, ht.eventually (ge_mem_nhds hδ)] with h hh ht'
  rw [tail, onSet_dilate (tailSet_meas _) (Real.sqrt_pos.mpr hh),
    LinearIsometryEquiv.norm_map]
  exact ht'

variable (E) in
theorem gaussian_good (hδ : 0 < δ) :
    ∀ᶠ h in lim0, ∀ S P : ℝ, 1 ≤ S → 1 ≤ P → Good h S P δ (gaussian h : Wave E) := by
  filter_upwards [tail_dilate hδ (gaussian 1 : Wave E),
    tail_dilate hδ (fourierH 1 (gaussian 1 : Wave E)), eventual_pos] with h hp hm hh
  intro S P hS hP
  refine ⟨norm_gaussian h, ?_, ?_⟩
  · rw [gaussian_dilate hh]
    exact (tail_mono _ (le_mul_of_one_le_right hδ.le hS)).trans hp
  · rw [gaussian_dilate hh, fourier_dilate hh]
    exact (tail_mono _ (le_mul_of_one_le_right hδ.le hP)).trans hm

variable (E) in
theorem suitable_gaussian {l : Filter ι} {h S P : ι → ℝ}
    (hh : Tendsto h l (𝓝[>] (0 : ℝ)))
    (hSP : ∀ᶠ i in l, 1 ≤ S i ∧ 1 ≤ P i) :
    Suitable l h S P (fun i => (gaussian (h i) : Wave E)) where
  hh := by
    filter_upwards [hh.eventually eventual_pos, hSP] with i hi h
    exact ⟨hi, zero_lt_one.trans_le h.1, zero_lt_one.trans_le h.2⟩
  good δ hδ := by
    filter_upwards [hh.eventually (gaussian_good E hδ), hSP] with i hi h using hi _ _ h.1 h.2

end Packet
end OAI.MathematicalPhysics.NewtonianGravity.Five
