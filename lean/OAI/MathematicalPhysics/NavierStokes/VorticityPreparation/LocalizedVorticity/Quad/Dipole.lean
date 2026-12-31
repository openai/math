module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PlanarDipole
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.LimitingProfile
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Real

/-! # Reading the dipole effect

The leading kernel for the disk convolution was calculated in
`VorticityPreparation.PlanarDipole`. The ideal template has vertical component odd in
the second coordinate. Plugging this template into the leading
term leaves just a strictly positive first component. We calculate
that taking the (negative) Lie derivative by this velocity gives
strictly positive read, then account for the errors.

See Paper I "The planar dipole coefficient". We only need
positivity (with power bounds), so do not calculate the limiting
constant.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric _root_.MeasureTheory Filter
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity.Quad.Dipole
open Quadratic
open scoped FastVector

def T (x : R3) := reVec ℂ (template x)

-- Explicit noncomputable: avoid an issue in ExplicitBoxing.
private noncomputable def flip : R2 ≃ₗᵢ[ℝ] R2 where
  toFun x := !₂[x 0, -x 1]
  invFun x := !₂[x 0, -x 1]
  left_inv := by intro x; ext i; fin_cases i <;> simp
  right_inv := by intro x; ext i; fin_cases i <;> simp
  map_add' := by intros; ext i; fin_cases i <;> simp [add_comm]
  map_smul' := by intros; ext i; fin_cases i <;> simp
  norm_map' := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

@[simp] private lemma flip_zero (y) : flip y 0 = y 0 := rfl
@[simp] private lemma flip_one (y) : flip y 1 = -y 1 := rfl

private lemma integral_flip (N) (f : R2 → R3) :
    (∫ y in disk N, f (flip y)) = ∫ y in disk N, f y := by
  have h : flip ⁻¹' disk N = disk N := by
    ext; simp [disk]
  simpa only [h] using flip.measurePreserving.setIntegral_preimage_emb
    flip.toHomeomorph.measurableEmbedding f (disk N)

def bulb (N : ℝ) (x : R3) :=
  ∫ y in disk N, vorticity T y x * y 1

lemma T_eq (x) : T x = gaussianKernel (1 : ℝ) x • axial x := by
  rw [T, template, reVec_ofRealVec]

lemma smooth_T : ContDiff ℝ ∞ T := (reVec ℂ).contDiff.comp contDiff_template

private lemma smooth_bulb (N) : ContDiff ℝ ∞ (bulb N) :=
  smooth_disk _ ((smooth_vorticity smooth_T).mul
    ((EuclideanSpace.proj 1 : R2 →L[ℝ] ℝ).contDiff.comp contDiff_fst))

private lemma slice (y x) :
    vorticity T y x = gaussianKernel (1 : ℝ) (pt (x 2) y) * (y 1 / 2) := by
  rw [vorticity, T_eq, pt_eq]
  rfl

private lemma odd_slice (y x) : vorticity T (flip y) x = -(vorticity T y x) := by
  have hn : ‖pt (x 2) (flip y)‖ = ‖pt (x 2) y‖ := by
    simp [pt_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  rw [slice, slice, gaussianKernel_real, gaussianKernel_real, hn, flip_one, neg_div _ (y 1), mul_neg]

lemma moment_eq (N P) :
    moment N P T = fun x => bulb N x • unitVec 0 := by
  funext x
  let f := fun y => vorticity T y x • lead P y x
  have hc : Continuous f := by
    have c := ((smooth_vorticity smooth_T).smul (smooth_lead P)).continuous
    -- infer composition before unifying the two presentations of f
    have d := c.comp (continuous_id.prodMk (continuous_const (y := x)))
    exact d
  have hid (y) :
      f y + f (flip y) = (vorticity T y x * y 1) • ((2 : ℝ) • unitVec 0) := by
    have he : lead P y x - lead P (flip y) x =
        y 1 • ((2 : ℝ) • unitVec 0) := by
      rw [lead_eq, lead_eq, flip_zero, flip_one]
      ext i; fin_cases i <;> simp
      ring
    unfold f
    rw [odd_slice, neg_smul, ← sub_eq_add_neg, ← smul_sub, he, smul_smul (vorticity ..)]
  apply smul_right_injective R3 (by norm_num : (2 : ℝ) ≠ 0)
  change (2 : ℝ) • (∫ y in disk N, f y) = _
  rw [two_smul ℝ]
  nth_rw 2 [← integral_flip N f]
  rw [← integral_add (g := fun y => f (flip y))
    (hc.continuousOn.integrableOn_compact (compact_disk _))
    ((hc.comp flip.continuous).continuousOn.integrableOn_compact (compact_disk _))]
  simp_rw [hid]
  rw [integral_smul_const, bulb, smul_comm]

private lemma bulb_ge (N) (h : 1 ≤ N) (x) : 0 < bulb 1 x ∧ bulb 1 x ≤ bulb N x := by
  have hn (y) : 0 ≤ vorticity T y x * y 1 := by
    rw [slice, mul_assoc, div_mul_eq_mul_div]
    exact mul_nonneg (gaussianKernel_nonneg _ _) (div_nonneg (mul_self_nonneg _) (by norm_num))
  have hc : Continuous (fun y => vorticity T y x * y 1) :=
    ((smooth_vorticity smooth_T).continuous.comp (continuous_id.prodMk continuous_const)).mul
      (EuclideanSpace.proj 1 : R2 →L[ℝ] ℝ).continuous
  constructor
  · let y : R2 := (1 / 2 : ℝ) • unitVec 1
    have hy : 0 < y 1 := by norm_num [y]
    have hp : 0 < vorticity T y x * y 1 := by
      rw [slice, gaussianKernel_real]; positivity
    refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hn)
      (hc.continuousOn.integrableOn_compact (compact_disk 1))).mpr
        (volume.measure_pos_of_mem_nhds (x := y) (inter_mem ?_ ?_))
    · exact hc.continuousAt.eventually_ne hp.ne'
    · apply closedBall_mem_nhds_of_mem
      rw [mem_ball_zero_iff]
      norm_num [y, spanN, norm_smul]
  · exact setIntegral_mono_set (hc.continuousOn.integrableOn_compact (compact_disk N))
      (.of_forall hn)
      ((closedBall_subset_closedBall (show spanN 1 ≤ spanN N by pay [h])).eventuallyLE)

private lemma pd_T (x) : partialDeriv 0 T x 1 = -(x 0 / 2) * T x 1 := by
  let linear : R3 →L[ℝ] ℝ := (-1 / 2 : ℝ) • EuclideanSpace.proj 2
  have eq (x) : T x 1 = gaussianKernel (1 : ℝ) x * linear x := by
    rw [T_eq]
    change _ * (-x 2 / 2) = _ * (-1 / 2 * x 2)
    ring
  rw [← partialDeriv_val _ (smooth_T.differentiable (by simp) _)]
  simp_rw [eq]
  rw [partialDeriv_mul _
    ((contDiff_gaussianKernel _).differentiable (by simp) _) linear.differentiableAt,
    partialDeriv_gaussianKernel, partialDeriv, linear.fderiv,
      show linear (unitVec 0) = 0 from mul_zero _]
  simp; ring

lemma signal (N P x) :
    lieBracket T (moment N P T) x 1 = x 0 / 2 * bulb N x * T x 1 := by
  rw [lieBracket, moment_eq,
    advect_smul _ ((smooth_bulb N).differentiable (by simp) x) (differentiableAt_const _),
    advect_const, advect_smul_left, advect_unitVec]
  simp [pd_T]
  ring

lemma smooth_signal (N P) : ContDiff ℝ ∞ (lieBracket T (moment N P T)) :=
  contDiff_trAdv lieBracket_op smooth_T (smooth_moment smooth_T _ _) (by simp)

lemma ideal : ∀ᶠ N in atTop, ∀ P,
    (fee N)⁻¹ ≤ (readChi (asC (lieBracket T (moment N P T)))).re := by
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : R3) 1).exists_isMinOn
    ⟨_, mem_closedBall_self zero_le_one⟩ (smooth_bulb 1).continuous.continuousOn
  have h0 := (bulb_ge 1 le_rfl y).1
  filter_upwards [eventually_ge_atTop 1, fee_large (10 * (bulb 1 y)⁻¹)] with N hN hf P
  rw [← one_mul (readChi _).re]
  refine readChi_compare (asC_smooth (smooth_signal N P)).continuous fun x hx => ?_
  rw [one_mul]
  change lieBracket T _ x 1 ≤ _
  rw [signal]
  obtain ⟨hx0, -, hx2⟩ := chi_support hx
  have hx' : bulb 1 y ≤ bulb N x :=
    (hy (mem_closedBall_zero_iff.mpr (norm_lt_one_of_chi hx).le)).trans (bulb_ge N hN x).2
  have hx0' : 1 / 4 ≤ x 0 := by linarith only [abs_lt.mp hx0]
  exact mul_le_mul_of_nonpos_right (by pay [hN, hf, h0, hx', hx0'])
    (template_one_neg (by linarith only [abs_lt.mp hx2])).le

end VorticityPreparation.LocalizedVorticity.Quad.Dipole

namespace VorticityPreparation.LocalizedVorticity.Quad
open Quadratic Dipole
open scoped FastVector

/-- Real version of a register. -/
def body (w : Register) (x : R3) := reVec ℂ (w.profile x)

variable {N : ℝ} {w : Register}

lemma asC_body (hw : w.Good N) : asC (body w) = w.profile :=
  funext fun x => ofRealVec_reVec (conjVec_eq_iff_im.mp (hw.real x))

private lemma body_close (hw : w.Good N) :
    JetBoundOn 6 1 1 (body w - T) univ (N ^ (-10 : ℝ)) := by
  have h : body w - T = fun x => reVec ℂ ((w.profile - template) x) :=
    funext fun _ => (map_sub _ _ _).symm
  rw [h]
  exact jet_reVF hw.jet_close

private lemma template_jet (k) : JetBoundOn k 1 1 T univ 10 :=
  jet_reVF (fun x _ => jetAt_template k x)

private lemma shape (hf : Funds N) (hw : w.Good N) :
    Shape N (body w) where
  smooth := (reVec ℂ).contDiff.comp hw.smooth
  sol := reVF_divg hw.smooth hw.div
  jet := by
    rw [← sub_add_cancel (body w) T]
    exact ((body_close hw).add (template_jet _)).weaken (by pay [hf.big])
  support := by
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra! hout
    exact hx (by rw [body, hw.supp (by pay [hf.big, hout]), map_zero])

namespace Dipole

variable {P : ℝ} {W : R3 → R3}

def model (N P) (W : R3 → R3) := P ^ 2 • far N P W

structure Trial (N P : ℝ) (W : R3 → R3) : Prop extends Shape N W where
  close : JetBoundOn 3 1 1 (W - T) univ (N ^ (-9 : ℝ))
  pitch : Pitch N P

variable (h : Trial N P W)
include h

private lemma Trial.expansion {x} (hx : ‖x‖ ≤ 2 * spanN N) :
    JetBoundAt 3 1 1 (model N P W - moment N P T) x
      (N ^ (-0.5 : ℝ)) :=
  h.pitch.expansion smooth_T h.smooth (h.jet.order (by decide)) h.close hx

private lemma Trial.lead {x} (hx : ‖x‖ ≤ 2 * spanN N) :
    JetBoundAt 3 1 1 (moment N P T) x (N ^ 4) :=
  h.pitch.moment_jet smooth_T ((template_jet _).weaken (by pay [h.pitch.big])) hx

private lemma Trial.model_jet {x} (hx : ‖x‖ ≤ 2 * spanN N) :
    JetBoundAt 3 1 1 (model N P W) x (N ^ 5) := by
  rw [← sub_add_cancel (model N P W) (moment N P T)]
  exact ((h.expansion hx).add (h.lead hx)).weaken (by pay [h.pitch.big])

private lemma Trial.velocity :
    JetBoundOn 3 1 1 (far N P W) (closedBall 0 (2 * spanN N)) (N ^ 5) := by
  intro x hx
  have hm := (h.model_jet (mem_closedBall_zero_iff.mp hx)).const_smul (P ^ 2)⁻¹
  have he : far N P W = (P ^ 2)⁻¹ • model N P W := by
    rw [model, inv_smul_smul₀ (pow_ne_zero _ h.pitch.pos.ne')]
  rw [he]
  exact hm.weaken (by pay [h.pitch.big, h.pitch.range])

private lemma Trial.bounded (x) :
    ‖lieBracket W (model N P W) x‖ ≤ N ^ 6 := by
  by_cases hx : ‖x‖ ≤ 2 * spanN N
  · exact ((h.jet.order (by decide) x (mem_univ _)).lieBracket (k := 2)
      (h.model_jet hx) zero_lt_one).norm_le.trans (by pay [h.pitch.big])
  have : lieBracket W (model N P W) x = 0 := by
    by_contra hn
    have hw := h.support (lieBracket_op.tsupport_left
      (subset_tsupport (lieBracket W (model N P W)) hn))
    exact hx (by pay [mem_closedBall_zero_iff.mp hw])
  rw [this, norm_zero]
  exact pow_nonneg (by pay [h.pitch.big]) _

private lemma Trial.error {x} (hx : ‖x‖ ≤ 1) :
    ‖lieBracket W (model N P W) x - lieBracket T (moment N P T) x‖ ≤
      N ^ (-0.4 : ℝ) := by
  have hx' : ‖x‖ ≤ 2 * spanN N := by pay [h.pitch.big, hx]
  have hm := JetAt.lie_error (h.jet.order (by decide) x (mem_univ _)) (k := 2)
    (h.lead hx') (h.close x (mem_univ _)) (h.expansion hx') zero_lt_one
  exact hm.norm_le.trans (by pay [h.pitch.big])

private lemma Trial.rise (hw : w.Good N) (hc : readCost ≤ fee N)
    (hi : (fee N)⁻¹ ≤ (readChi (asC (lieBracket T (moment N P T)))).re) :
    tone w (response N P W) ∈ Icc (N ^ (-10 : ℝ)) (N ^ 10) := by
  let X := lieBracket W (model N P W)
  let Y := lieBracket T (moment N P T)
  have hx : Continuous (asC X) := by
    have hm : ContDiff ℝ ∞ (model N P W) :=
      (contDiff_const (c := P ^ 2)).smul (smooth_far h.smooth N P)
    exact (asC_smooth (contDiff_trAdv (k := ∞) lieBracket_op h.smooth hm (by simp))).continuous
  have hy : Continuous (asC Y) := (asC_smooth (smooth_signal N P)).continuous
  have h1 := hw.read_close hx (fun x => (norm_asC ..).le.trans (h.bounded x))
  have h2 : ‖readChi (asC X) - readChi (asC Y)‖ ≤
      (∫ x, |chi x|) * N ^ (-0.4 : ℝ) := by
    rw [← readChi_sub hx hy, ← map_sub]
    exact norm_readChi_le _ (fun x hx =>
      (norm_asC ..).le.trans (h.error (norm_lt_one_of_chi hx).le))
  have err : (readChi (asC Y)).re - tone w X ≤ (fee N)⁻¹ / 2 := by
    rw [tone_apply, ← Complex.sub_re]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_sub_rev]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (readChi (asC X)) _).trans ?_
    unfold readCost at hc
    pay [h.pitch.big, h1, h2, hc, show 0 ≤ ∫ x, |chi x| from integral_nonneg fun _ => abs_nonneg _]
  change _ ≤ (readChi (asC Y)).re at hi
  have hlo : (fee N)⁻¹ / 2 ≤ tone w X := by tiny_linarith only [hi, err]
  have hhi : tone w X ≤ readCost * N ^ 6 :=
    (le_abs_self _).trans (tone_bound hw h.bounded)
  have he : tone w X = P ^ 2 * tone w (response N P W) := by
    have : X = P ^ 2 • response N P W := lieBracket_op.const_smul_right_pi ..
    rw [this, map_smul, smul_eq_mul]
  constructor <;> pay [he, hlo, hhi, hc, h.pitch.big, h.pitch.range]

end Dipole

theorem chart_eventually :
    ∀ᶠ N in atTop, ∀ w : Register, w.Good N →
    ∀ P ∈ Icc N (N ^ 3), Chart N P (body w) w := by
  filter_upwards [funds, fee_large readCost, ideal] with N hf hc hi w hw P hp
  have t : Trial N P (body w) :=
    ⟨shape hf hw, ((body_close hw).order (by decide)).weaken (by pay [hf.big]),
      hf, hp⟩
  exact ⟨t.toShape, t.pitch, hw, ⟨(by norm_num : (0 : ℝ) ≤ 10).trans ten_le_readCost, hc⟩,
    asC_body hw, t.velocity, t.rise hw hc (hi P)⟩

end VorticityPreparation.LocalizedVorticity.Quad

end

end OAI.MathematicalPhysics.NavierStokes
