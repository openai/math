module

public import Mathlib.MeasureTheory.Function.Jacobian
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.CompactKernelsForParametrix
public import OAI.Analysis.Calculus.JetBounds.Integral
public import OAI.Analysis.Calculus.JetBounds.Special
public import OAI.Analysis.VectorCalculus.Volume
public import OAI.Analysis.VectorCalculus.Adjugate
public import Mathlib.Analysis.InnerProductSpace.Positive
import OAI.Analysis.HeatKernel.Positive

/-! # Frozen kernel: spatial estimates

We cut the Gaussian at a large but affordable radius *in its own
normalized coordinates*, independent of observation time.

* Radial law: Gevrey estimates and radial cutoff error.
* `Frame`: coordinate data (no dynamical assumptions). Defines an
  affine pushforward `law` of the radial `snow`. Provides pointwise
  estimates and smoothing in its frame units.

Also frame algebra and **calibration** (second half). See `Cloud` for evolving covariances
and approximation to the heat equation; there the error reduces to two
fixed combinations (`radial_error` here), tiny even by spectral standards.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric Filter _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Purify.PM

section
open Brush
variable (p : TierBudgets)

/-- Outer radius of the truncated density (in unit coordinates). -/
abbrev radius := p.tierBudget 156000

def mass := ∫ v : R3, p.frost (‖v‖ ^ 2)
def radial (q : ℝ) := p.frost q / mass p

lemma frost_nonneg (q : ℝ) : 0 ≤ p.frost q :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.exp_pos _).le

lemma frost_zero {q} (hq : radius p ^ 2 ≤ q) : p.frost q = 0 := by
  rw [TierBudgets.frost, Real.smoothTransition.zero_of_nonpos, zero_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
  exact sub_nonpos.mpr ((one_le_div (by payfund [])).mpr hq)

lemma frost_low {q} (hq : q ≤ radius p ^ 2 / 2) : p.frost q = Real.exp (-q / 4) := by
  rw [TierBudgets.frost, Real.smoothTransition.one_of_one_le, one_mul]
  have h : q / p.tierBudget 156000 ^ 2 ≤ 1 / 2 :=
    (div_le_iff₀ (by payfund [])).mpr (hq.trans_eq (by rw [one_div, inv_mul_eq_div]))
  linarith only [h]

lemma frost_smooth : ContDiff ℝ ∞ p.frost :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul
    (contDiff_const.sub (contDiff_id.div_const _)))).mul
    (contDiff_id.neg.div_const _).exp

lemma mass_ge : 1 ≤ mass p := by
  let f (x : R3) := p.frost (‖x‖ ^ 2)
  have hc : Continuous f := (frost_smooth p).continuous.comp (continuous_id.norm.pow _)
  have hi : Integrable f := by
    refine hc.integrable_of_hasCompactSupport (.of_support_subset_isCompact
      (isCompact_closedBall 0 (radius p)) fun x hx => ?_)
    rw [mem_closedBall_zero_iff]
    by_contra! h
    exact hx (frost_zero p (pow_le_pow_left₀ (p.pos _).le h.le _))
  let B := closedBall (0 : R3) 1
  calc
    _ ≤ ∫ _x in B, (1 / 2 : ℝ) := by
      rw [setIntegral_const, Measure.real, EuclideanSpace.volume_closedBall_fin_three]
      simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal
        (show 0 ≤ Real.pi * 4 / 3 by positivity), smul_eq_mul]
      linarith [Real.two_le_pi]
    _ ≤ ∫ x in B, f x := by
      refine setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
        hi.integrableOn measurableSet_closedBall fun x hx => ?_
      have hx' : ‖x‖ ^ 2 ≤ 1 := by payfund [mem_closedBall_zero_iff.mp hx]
      rw [show f x = _ from frost_low p (hq := by payfund [hx'])]
      exact le_trans (by linarith) (Real.add_one_le_exp _)
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun _ => frost_nonneg p _)

lemma radial_smooth : ContDiff ℝ ∞ (radial p) :=
  (frost_smooth p).div_const _

lemma radial_jet (k q) : JetBoundAt k 2 1 (radial p) q (256 * Real.exp (-q / 4)) := by
  let a := (-2 / p.tierBudget 156000 ^ 2)
  have cid : ContDiffAt ℝ k (fun x => x) q := contDiffAt_id
  let b : ℝ := -1 / 4
  have hi : jetSeminorm k 2 1 (fun x => x) q ≤ 1 := jetSeminorm_id.trans (max_le zero_le_one le_rfl)
  have h1 : JetBoundAt k 2 1 (fun x => Real.smoothTransition (a • x + 2)) q 36 := by
    refine (jetAt_smoothTransition _).comp'
      ((cid.const_smul _).add contDiffAt_const) ?_
    rw [jetSeminorm_add_const (cid.const_smul _), jetSeminorm_const_smul _ cid]
    unfold a
    payfund [hi]
  have h2 : JetBoundAt k 2 1 (fun x => Real.exp (b • x)) q (2 * Real.exp (-q / 4)) := by
    refine (jetAt_exp (cid.const_smul _)).weaken ?_
    rw [jetSeminorm_const_smul _ cid, Real.exp_add, show b • q = -q / 4 by dsimp [b]; ring]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    refine (Real.exp_le_exp.mpr (show _ ≤ 1 / 4 by unfold b; payfund [hi])).trans ?_
    have h := Real.add_one_le_exp (-(1 / 4))
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h
    exact h.trans (by norm_num)
  have hh := (h1.mul h2).const_smul (mass p)⁻¹
  refine (hh.congr ?_).weaken ?_
  · filter_upwards with x
    simp only [radial, TierBudgets.frost, a, b, smul_eq_mul]
    ring_nf
  · payfund [mass_ge p, Real.exp_pos (-q / 4)]

lemma radial_deriv (q) : HasDerivAt (radial p) (deriv (radial p) q) q :=
  ((radial_smooth p).differentiable (by simp) q).hasDerivAt

lemma radial_deriv2 (q) :
    HasDerivAt (deriv (radial p)) (deriv (deriv (radial p)) q) q :=
  have h : ContDiff ℝ ∞ (deriv (radial p)) :=
    ContDiff.deriv' (by simpa using radial_smooth p)
  (h.differentiable (by simp) q).hasDerivAt

lemma radial_low {q} (hq : q < radius p ^ 2 / 2) :
    deriv (radial p) q = -radial p q / 4 := by
  have he : radial p =ᶠ[𝓝 q] (fun x => Real.exp (-x / 4) / mass p) :=
    (gt_mem_nhds hq).mono fun x hx => by rw [radial, frost_low p hx.le]
  rw [he.deriv_eq, he.self_of_nhds,
    (((hasDerivAt_id' q).fun_neg.div_const 4).exp.div_const _).deriv]
  ring

lemma radial_error (q) :
    |radial p q / 2 + 2 * deriv (radial p) q| ≤ (p.bond 155900)⁻¹ ∧
    |deriv (radial p) q + 4 * deriv (deriv (radial p)) q| ≤ (p.bond 155900)⁻¹ := by
  rcases lt_or_ge q (radius p ^ 2 / 2) with h | h
  · have he : deriv (radial p) =ᶠ[𝓝 q] (fun x => -radial p x / 4) :=
      (gt_mem_nhds h).mono fun _ hx => radial_low p hx
    rw [he.deriv_eq, ((radial_deriv p q).fun_neg.div_const 4).deriv, radial_low p h]
    ring_nf
    constructor <;> payfund []
  · have hq : Real.exp (-q / 4) ≤ (p.bond 156000)⁻¹ := by
      rw [p.bond_eq, ← Real.exp_neg, Real.exp_le_exp, neg_div, neg_le_neg_iff]
      payfund [h]
    have hj := radial_jet p 2 q
    have h1 := hj.iter_le zero_lt_one (by decide : 1 ≤ 2)
    have h2 := hj.iter_le zero_lt_one le_rfl
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at h1
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', iteratedDeriv_one] at h2
    norm_num [Nat.factorial] at h1 h2
    constructor <;> payfund [hq, hj.norm_le, h1, h2]

lemma snow_smooth : ContDiff ℝ ∞ p.snow :=
  (radial_smooth p).comp (contDiff_id.norm_sq ℝ)

lemma _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets.snow_nonneg
    (x) : 0 ≤ p.snow x :=
  div_nonneg (frost_nonneg p _) (zero_le_one.trans (mass_ge p))

lemma _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets.snow_mass
    : ∫ x, p.snow x = 1 := by
  unfold TierBudgets.snow; rw [integral_div]
  exact div_self (zero_lt_one.trans_le (mass_ge p)).ne'

lemma snow_support : tsupport p.snow ⊆ closedBall 0 (radius p) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra! h
  apply hx
  rw [TierBudgets.snow, frost_zero p (by payfund [h]), zero_div]

lemma _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets.snow_wash
    : Wash p.snow (p.tierBudget 156001) 1 where
  smooth := snow_smooth p
  supp := (snow_support p).trans (closedBall_subset_ball (by payfund []))
  l1 := by simp only [abs_of_nonneg (p.snow_nonneg _), p.snow_mass, le_rfl]

lemma snow_jet (k x) :
    JetBoundAt k 2 (p.tierBudget 156001)⁻¹ p.snow x 256 := by
  by_cases h : x ∈ tsupport p.snow
  · have hn := mem_closedBall_zero_iff.mp (snow_support p h)
    have he : Real.exp (-(‖x‖ ^ 2) / 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div, neg_nonpos]; positivity)
    refine ((radial_jet p k _).comp' (contDiffAt_id.norm_sq ℝ) ?_).weaken
      (mul_le_of_le_one_right (by norm_num) he)
    have hz := jetSeminorm_norm_sq (x := x) (a := 0) (k := k) (σ := 2)
      (show 0 ≤ (p.tierBudget 156001)⁻¹ by payfund [])
    simp only [sub_zero] at hz
    exact hz.trans (by payfund [hn])
  · exact (JetBoundAt.zero_of_notMem h).weaken (by norm_num)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integration window with a margin. -/
def disk := closedBall (0 : R3) (p.tierBudget 156001)

@[simp] lemma disk_zero : 0 ∈ disk p := mem_closedBall_self (p.pos _).le

lemma disk_volume : volume.real (disk p) ≤ p.tierBudget 156002 := by
  exact (volume_closedBall_le _ (by payfund [])).trans (by payfund [])

lemma _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets.mistY_small
    {z} (hz : z ∈ tsupport p.snow) :
    ‖p.mistY z‖ < p.mist := by
  rw [p.mistY_apply, norm_smul, norm_unitVec]
  payfund [PiLp.norm_apply_le z 1, mem_closedBall_zero_iff.mp (snow_support p hz)]

lemma snow_smooths {f : R3 → E} {H} (k)
    (hf : ContinuousOn f (disk p)) (hb : ∀ v ∈ disk p, ‖f v‖ ≤ H) :
    JetBoundAt k 2 (p.tierBudget 156001)⁻¹ (act p.snow f) 0 (p.tierBudget 156003 * H) := by
  have hH := hb 0 (disk_zero p)
  have hc := (p.snow_wash.left_cx hf).of_le (nat_le_infty k)
  refine ((SpatialContDiffOn.jetAt_integral_const (hf := hc) (isCompact_closedBall ..) univ_mem
    (C := 256 * H) (μ := volume) ?_).weaken (by payfund [disk_volume p, hH])).congr ?_
  · intro v hv
    refine JetBoundAt.smul ?_ ((JetBoundAt.const _).weaken (hb v hv))
    simp only [sub_eq_add_neg]
    exact (snow_jet p k _).pull (-ContinuousLinearMap.id ℝ R3) (by simp)
  · filter_upwards [closedBall_mem_nhds _ zero_lt_one] with x hx
    apply Wash.translate_cut
    intro w hw
    have hw' := mem_closedBall_zero_iff.mp (snow_support p hw)
    exact mem_closedBall_zero_iff.mpr (by payfund [mem_closedBall_zero_iff.mp hx, hw'])

/-! ### Affine pushforwards

Coordinates for using a frozen law at one pair of times. Rotation choice irrelevant.
-/

/-- An affine frame; offsets sampled by sending the radial density under
`z ↦ A z - d`. The "covariance" `cov` is `A` times its transpose (so **not**
literally the probabilistic covariance: even for an uncut law there would
be a factor of two). -/
structure Frame where
  A : Mat 3 3
  det : A.det ≠ 0
  d : R3

namespace Frame

variable (P : Frame)

def B := P.A.inverse
def vol := |P.A.det|
def cov := P.A * transp P.A

/-- Sampling map (inverse `label`). -/
def point (z : R3) := P.A z - P.d
def label (w : R3) := P.B (w + P.d)

/-- Frozen kernel. -/
def law (w : R3) := p.snow (P.label w) / P.vol

lemma vol_pos : 0 < P.vol := abs_pos.mpr P.det

@[trop_rule] lemma vol_rule : Tropical.Trop.Trigger P.vol (0 < P.vol) := P.vol_pos

lemma AB : P.A * P.B = 1 := mat_mul_inverse P.det
lemma BA : P.B * P.A = 1 := mat_inverse_mul P.det

@[simp] lemma AB_apply (z) : P.A (P.B z) = z := by rw [← mul_apply_eq_comp, P.AB]; rfl
@[simp] lemma BA_apply (z) : P.B (P.A z) = z := by rw [← mul_apply_eq_comp, P.BA]; rfl

@[simp] lemma point_label (w) : P.point (P.label w) =
    w := by rw [point, label, AB_apply, add_sub_cancel_right]
@[simp] lemma label_point (z) : P.label (P.point z) = z := by simp [label, point]

lemma point_surj : Function.Surjective P.point := fun _ => ⟨_, P.point_label _⟩
lemma point_cont : Continuous P.point := P.A.continuous.sub continuous_const

lemma label_smooth : ContDiff ℝ ∞ P.label :=
  P.B.contDiff.comp (contDiff_id.add contDiff_const)

lemma integral_image (f : R3 → E) {s : Set R3} (hs : MeasurableSet s) :
    ∫ w in P.point '' s, f w = ∫ z in s, P.vol • f (P.point z) := by
  have hi : Function.Injective P.point := Function.LeftInverse.injective P.label_point
  have hd (z) : HasFDerivAt P.point P.A z := P.A.hasFDerivAt.sub_const _
  exact integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun z _ => (hd z).hasFDerivWithinAt) hi.injOn f

lemma integral_eq (f : R3 → E) :
    ∫ w, f w = ∫ z, P.vol • f (P.point z) := by
  simpa only [image_univ, P.point_surj.range_eq, setIntegral_univ] using
    P.integral_image f MeasurableSet.univ

lemma law_point (z) : P.law p (P.point z) = p.snow z / P.vol := by simp only [law, label_point]

lemma law_smooth : ContDiff ℝ ∞ (P.law p) :=
  ((snow_smooth p).comp P.label_smooth).div_const _

lemma law_nonneg (w) : 0 ≤ P.law p w :=
  div_nonneg (p.snow_nonneg _) P.vol_pos.le

lemma law_mass : ∫ w, P.law p w = 1 := by
  rw [P.integral_eq]
  simp_rw [P.law_point, smul_eq_mul, mul_div_cancel₀ _ P.vol_pos.ne']
  exact p.snow_mass

lemma act_eq (f : R3 → E) (x : R3) :
    act (P.law p) f x = ∫ z, p.snow z • f (x + P.point z) := by
  rw [act, P.integral_eq]
  simp_rw [P.law_point, smul_smul, mul_div_cancel₀ _ P.vol_pos.ne']

lemma support : tsupport (P.law p) ⊆ P.point '' disk p := by
  have hc : IsCompact (disk p) := isCompact_closedBall ..
  refine closure_minimal ?_ (hc.image P.point_cont).isClosed
  rintro w hw
  refine ⟨P.label w, ?_, P.point_label w⟩
  have hz : P.label w ∈ Function.support p.snow :=
    fun h => hw (by rw [law, h, zero_div])
  exact ball_subset_closedBall (p.snow_wash.supp (subset_tsupport _ hz))

def Fits (r : ℝ) := MapsTo P.point (disk p) (ball 0 r)

variable {p P} {r : ℝ} in
lemma Fits.wash (h : P.Fits p r) : Wash (P.law p) r 1 where
  smooth := P.law_smooth p
  supp := (P.support p).trans (mapsTo_iff_image_subset.mp h)
  l1 := by simp only [abs_of_nonneg (P.law_nonneg p _), P.law_mass p, le_rfl]

variable {p P} {r : ℝ} in
lemma Fits.smooths (h : P.Fits p r)
    (k) {f : R3 → E} {x H}
    (hf : ContinuousOn f (ball x r)) (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ H) :
    JetBoundAt k 2 (p.tierBudget 156001)⁻¹ (fun z => act (P.law p) f (x + P.A z)) 0
      (p.tierBudget 156003 * H) := by
  have hm : MapsTo (fun z => x + P.point z) (disk p) (ball x r) := by
    intro z hz
    simpa using h hz
  refine (snow_smooths p k (hf.comp (continuousOn_const.add P.point_cont.continuousOn)
    hm) (fun _ hz => hb _ (hm hz))).congr ?_
  apply Eventually.of_forall
  intro z
  beta_reduce
  rw [P.act_eq, act]
  simp only [Pi.add_apply, Function.comp_apply, point, map_add, add_sub_assoc, add_assoc]

/-! ### Derivatives -/

/-- Density evaluated in frame coordinates; easier to differentiate. -/
def unitLaw (z : R3) := p.snow z / P.vol

lemma jet (k z) :
    JetBoundAt k 2 (p.tierBudget 156001)⁻¹ (P.unitLaw p) z (256 / P.vol) := by
  have h := (snow_jet p k z).const_smul P.vol⁻¹
  unfold unitLaw
  simpa only [Real.norm_eq_abs, abs_inv, abs_of_pos P.vol_pos, smul_eq_mul, inv_mul_eq_div]
    using h

lemma unitLaw_smooth : ContDiff ℝ ∞ (P.unitLaw p) :=
  (snow_smooth p).div_const _

lemma label_deriv (w) : HasFDerivAt P.label P.B w := by
  unfold label
  simpa only [map_add] using (P.B.hasFDerivAt (x := w)).add_const (P.B P.d)

lemma grad (w) : fderiv ℝ (P.law p) w =
    (fderiv ℝ (P.unitLaw p) (P.label w)).comp P.B :=
  (((P.unitLaw_smooth p).differentiable (by simp) _).hasFDerivAt.comp w (P.label_deriv w)).fderiv

lemma hess (w u v) : fderiv ℝ (fderiv ℝ (P.law p)) w u v =
    fderiv ℝ (fderiv ℝ (P.unitLaw p)) (P.label w) (P.B u) (P.B v) := by
  let L := (ContinuousLinearMap.compL ℝ R3 R3 ℝ).flip P.B
  have h : Differentiable ℝ (fderiv ℝ (P.unitLaw p)) :=
    ((P.unitLaw_smooth p).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have he : fderiv ℝ (P.law p) = L ∘ (fderiv ℝ (P.unitLaw p) ∘ P.label) :=
    funext (P.grad p)
  rw [he, (L.hasFDerivAt.comp w ((h _).hasFDerivAt.comp _ (P.label_deriv w))).fderiv]
  rfl

lemma law_bound (w) : ‖P.law p w‖ ≤ 256 / P.vol :=
  (P.jet p 1 (P.label w)).norm_le

lemma grad_bound (z) :
    ‖fderiv ℝ (P.unitLaw p) z‖ ≤ p.tierBudget 156002 / P.vol :=
  ((P.jet p 1 z).fderiv_le (by payfund []) le_rfl).trans (by payfund [])

lemma hess_bound (z) :
    ‖fderiv ℝ (fderiv ℝ (P.unitLaw p)) z‖ ≤ p.tierBudget 156002 / P.vol := by
  have hr : 0 < (p.tierBudget 156001)⁻¹ := by payfund []
  refine (((P.jet p (1 + 1) z).fderiv hr).fderiv_le hr le_rfl).trans ?_
  norm_num; payfund []

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma plot (k) (L : F →L[ℝ] R3) (x y) {s}
    (hs : ‖P.B.comp L‖ * s ≤ (p.tierBudget 156001)⁻¹) :
    JetBoundAt k 2 s (fun z => P.law p (x + L z)) y (256 / P.vol) := by
  refine ((P.jet p k (P.label x + _)).pull _ hs).congr ?_
  apply Eventually.of_forall
  intro z
  suffices P.label (x + L z) = P.label x + P.B (L z) from congrArg (P.unitLaw p) this
  rw [label, label, add_right_comm, map_add]

variable {p P} {r : ℝ} in
/-- Jet estimate on a plot for merely continuous input. -/
lemma Fits.plot (h : P.Fits p r) (k)
    {f : R3 → E} (L : F →L[ℝ] R3) (x y) {s H}
    (hs : ‖P.B.comp L‖ * s ≤ (p.tierBudget 156001)⁻¹)
    (hf : ContinuousOn f (ball (x + L y) r)) (hb : ∀ z ∈ ball (x + L y) r, ‖f z‖ ≤ H) :
    JetBoundAt k 2 s (fun z => act (P.law p) f (x + L z)) y (p.tierBudget 156003 * H) := by
  have hh := h.smooths k hf hb
  rw [show (0 : R3) = -P.B (L y) + P.B.comp L y by simp] at hh
  refine (hh.pull _ hs).congr ?_
  exact Eventually.of_forall fun z => by simp [add_assoc]

end Frame
end

/-! ## Frame algebra and calibration

Factoring a positive definite covariance; operator estimates; determinant/trace
identities in unit coordinates. The opening section is ordinary-scale linear algebra,
independent of the particular bank.

Also the **calibration** of the two special heat kernels. When the covariance
is close to the ideal on each coordinate vector, we do the coupling through
the PSD square root and get strong approximation, even in total variation
for the scrub. Includes verification of the ideal scrub's properties.

* `Frame.White.pristine`, `Frame.Pristine.fine`, `Frame.Pristine.scrub`
* `Frame.White.heat`
* `TierBudgets.scrub_fine`
-/

namespace Frame

/-- PSD frame. Can calibrate a cloud by choosing such a factor. -/
structure White (P : Frame) : Prop where
  symm : transp P.A = P.A
  positive (x) : 0 ≤ dot x (P.A x)

lemma exists_white {S : Mat 3 3} (hs : transp S = S)
    (hp : ∀ x, x ≠ 0 → 0 < dot x (S x)) (d : R3) :
    ∃ P : Frame, P.cov = S ∧ P.d = d ∧ P.White := by
  have hd : S.det ≠ 0 := by
    intro h
    refine (LinearMap.det_eq_zero_iff_ker_ne_bot.mp
      (show S.toLinearMap.det = 0 from h)) (LinearMap.ker_eq_bot'.mpr ?_)
    intro x (hx : S x = 0)
    by_contra he
    simpa [hx] using hp x he
  have hS : S.IsPositive := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · change inner ℝ (S x) y = inner ℝ x (S y)
      simpa [hs, dot_eq_inner] using dot_transp S x y
    · change 0 ≤ inner ℝ (S x) x
      by_cases hx : x = 0
      · simp [hx]
      rw [← dot_eq_inner, dot_comm]
      exact (hp x hx).le
  obtain ⟨A, hA, he⟩ := KernelOperators.exists_sqrt hS
  have hsA : transp A = A := (KernelOperators.transp_eq A).trans hA.isSelfAdjoint.star_eq
  rw [← he, mat_det_mul] at hd
  refine ⟨⟨A, left_ne_zero_of_mul hd, d⟩, ?_, rfl, ⟨hsA, fun x => ?_⟩⟩
  · simpa only [cov, hsA] using he
  · rw [dot_comm, dot_eq_inner]
    exact hA.2 x

variable (P : Frame)

lemma cov_symm : transp P.cov = P.cov := by simp [cov, transp_mul, transp_transp]

lemma det_cov : P.cov.det = P.vol ^ 2 := by
  rw [cov, mat_det_mul, det_transp, vol, sq_abs, sq]

lemma det_cov_ne : P.cov.det ≠ 0 := by rw [det_cov]; payfund []

lemma inv_cov : P.cov.inverse = transp P.B * P.B := by
  rw [cov, mat_inverse_mul_rev, ← transp_inverse]
  rfl

lemma vol_upper : P.vol ≤ ‖P.A‖ ^ 3 := mat_det_le _

lemma vol_lower : P.vol⁻¹ ≤ ‖P.B‖ ^ 3 := by
  have h := mat_det_le P.B
  simpa only [B, det_inverse, abs_inv, vol] using h

lemma quadratic (x) : dot x (P.cov x) = ‖transp P.A x‖ ^ 2 := by
  rw [← dot_self, dot_transp]; rfl

lemma metric (x y) : dot x (P.cov.inverse y) = dot (P.B x) (P.B y) := by
  rw [P.inv_cov, mul_apply_eq_comp, dot_comm, dot_transp, dot_comm]

lemma metric_symm (x y) : dot x (P.cov.inverse y) = dot y (P.cov.inverse x) := by
  rw [P.metric, P.metric, dot_comm]

lemma upper_bound {c} (hc : 0 ≤ c) (h : ∀ x, dot x (P.cov x) ≤ c ^ 2 * ‖x‖ ^ 2) :
    ‖P.A‖ ≤ c := by
  rw [← norm_transp]
  refine (transp P.A).opNorm_le_bound hc fun x => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [← quadratic, mul_pow]
  exact h x

lemma axis_bound {c} (hc : 0 < c) (v : R3)
    (h : ∀ x, c ^ 2 * (dot x v) ^ 2 ≤ dot x (P.cov x)) :
    ‖P.B v‖ ≤ c⁻¹ := by
  have hh := h (P.cov.inverse v)
  rw [← mul_apply_eq_comp, mat_mul_inverse P.det_cov_ne,
    one_apply_eq_self, dot_comm, metric, dot_self] at hh
  payfund [hh, hc]

lemma lower_bound {c} (hc : 0 < c) (h : ∀ x, c ^ 2 * ‖x‖ ^ 2 ≤ dot x (P.cov x)) :
    ‖P.B‖ ≤ c⁻¹ := by
  rw [← norm_transp]
  refine (transp P.B).opNorm_le_bound (by positivity) fun v => ?_
  have hh := h (transp P.B v)
  rw [quadratic, ← mul_apply_eq_comp, ← transp_mul, BA, transp_one] at hh
  change _ ≤ ‖v‖ ^ 2 at hh
  payfund [hh, hc]

lemma trace (Y : Mat 3 3) :
    mtrace (P.cov.inverse * (Y * transp Y)) = ∑ i, ‖P.B (Y (unitVec i))‖ ^ 2 := by
  rw [← mul_assoc, mtrace_mul, mtrace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dot_self, ← P.metric, mentry, ← dot_unitVec_right,
    mul_apply_eq_comp, dot_transp, dot_comm]
  rfl

variable {P}

/-- Approximate eigenvector estimate for a PSD square root, down to
and including eigenvalue zero. -/
lemma White.eigen (h : P.White) (x : R3) {c : ℝ} (hc : 0 ≤ c) :
    ‖P.A x - c • x‖ ^ 2 ≤ ‖x‖ * ‖P.cov x - c ^ 2 • x‖ := by
  let y := P.A x - c • x
  have he : P.cov x - c ^ 2 • x = P.A y + c • y := by
    rw [cov, h.symm, mul_apply_eq_comp]
    unfold y
    rw [map_sub, map_smul, smul_sub, smul_smul, sq]
    abel
  have hd : dot x (P.A y - c • y) = ‖y‖ ^ 2 := by
    conv_rhs => rw [← dot_self]; lhs; unfold y
    rw [dot_sub_right, dot_smul_right, dot_sub_left, dot_smul_left, ← dot_transp, h.symm]
  change ‖y‖ ^ 2 ≤ _
  rw [← hd, he]
  refine (le_abs_self _).trans ((norm_dot_le x (P.A y - c • y)).trans ?_)
  gcongr
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, norm_add_sq_real, ← dot_eq_inner, dot_smul_right, dot_comm]
  linarith only [mul_nonneg hc (h.positive y)]

end Frame

/-! ### Calibration: ideal scrub -/

open Brush

lemma columns {A : Mat 3 3} {c}
    (h : ∀ i, ‖A (unitVec i)‖ ≤ c) : ‖A‖ ≤ 3 * c := by
  apply (norm_mat_le A).trans
  simpa using Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => h i)

variable (p : TierBudgets)

@[trop_rule]
lemma rate_bounds (i) : Tropical.Trop.Trigger (p.scrubRate i)
    (p.scrubB ≤ p.scrubRate i ∧ p.scrubRate i ≤ p.scrubK) := by
  change p.scrubB ≤ p.scrubRate i ∧ _
  unfold TierBudgets.scrubRate
  split <;> constructor <;> payfund []

lemma scrubD_norm : ‖p.scrubD‖ ≤ p.scrubB⁻¹ :=
  norm_matDiag_le fun _ => by payfund []

lemma scrubD_lower (z : R3) : ‖z‖ ≤ p.scrubK * ‖p.scrubD z‖ := by
  apply norm_le_mul_of_coords (by payfund [])
  intro i
  rw [TierBudgets.scrubD, matDiag_apply, norm_mul]
  payfund []

def idealFrame : Frame where
  A := p.scrubD
  det := by
    rw [TierBudgets.scrubD, det_matDiag, Finset.prod_ne_zero_iff]
    exact fun _ _ => by payfund []
  d := 0

lemma ideal_law : (idealFrame p).law p = p.washK := by
  funext w
  simp only [Frame.law, idealFrame, Frame.label, add_zero]
  rfl

namespace Frame

variable {P : Frame}

lemma integral_disk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} (hf : Function.support f ⊆ P.point '' disk p) :
    (∫ w, f w) = ∫ z in disk p, P.vol • f (P.point z) := by
  rw [P.integral_eq]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => ?_)).symm
  have : f (P.point z) = 0 := by
    by_contra h
    obtain ⟨z', hz', he⟩ := hf h
    have hh := congrArg P.label he
    rw [label_point, label_point] at hh
    exact hz (hh ▸ hz')
  rw [this, smul_zero]

/-- Enough for calibration rather than mere smoothing. The shift is tiny
and the factor is very close to ideal-scrub shape. -/
structure Pristine (P : Frame) : Prop where
  shift : ‖P.d‖ ≤ p.T ^ (-0.95 : ℝ)
  shape : ‖p.scrubD - P.A‖ ≤ p.T ^ (-0.95 : ℝ)

lemma pristine_ideal : (idealFrame p).Pristine p :=
  ⟨by simp only [idealFrame, norm_zero]; payfund [],
   by simp only [idealFrame, sub_self, norm_zero]; payfund []⟩

lemma White.diagonal (h : P.White) {d : Fin 3 → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hc : ‖P.cov - matDiag d ^ 2‖ ≤ p.V ^ (-0.01 : ℝ)) :
    ‖P.A - matDiag d‖ ≤ p.V ^ (-0.004 : ℝ) := by
  refine (columns (c := p.V ^ (-0.005 : ℝ)) ?_).trans (by payfund [])
  intro i
  rw [sub_apply, matDiag_unitVec]
  have hh := (P.cov - matDiag d ^ 2).le_opNorm (unitVec i)
  rw [sub_apply, sq, mul_apply_eq_comp, matDiag_unitVec,
    map_smul, matDiag_unitVec, smul_smul, ← sq] at hh
  rw [← sq (matDiag d)] at hh
  payfund [hc, hh, h.eigen (unitVec i) (hd i), norm_unitVec (𝕜 := ℝ) i]

lemma White.pristine (h : P.White) (hd : ‖P.d‖ ≤ p.T ^ (-0.95 : ℝ))
    (hc : ‖P.cov - p.scrubD ^ 2‖ ≤ p.V ^ (-0.01 : ℝ)) :
    P.Pristine p :=
  ⟨hd, (norm_sub_rev ..).le.trans
    ((h.diagonal p (fun _ => by payfund []) hc).trans (by payfund []))⟩

namespace Pristine

variable {p} (h : P.Pristine p)
include h

lemma fits : P.Fits p p.mist := by
  have ha := norm_sub_le p.scrubD (p.scrubD - P.A)
  rw [sub_sub_cancel] at ha
  have ha' : ‖P.A‖ ≤ 10 * p.scrubB⁻¹ := by payfund [ha, h.shape, scrubD_norm p]
  intro z hz
  have hz' := mem_closedBall_zero_iff.mp hz
  rw [point, mem_ball_zero_iff]
  payfund [ha', h.shift, hz']

lemma backward : ‖P.B‖ ≤ p.tierBudget 190002 := by
  refine P.B.opNorm_le_bound (by payfund []) fun z => ?_
  have hz := scrubD_lower p (P.B z)
  have hb : ‖p.scrubD (P.B z)‖ ≤ ‖z‖ + p.T ^ (-0.95 : ℝ) * ‖P.B z‖ := by
    rw [show p.scrubD (P.B z) = z + (p.scrubD - P.A) (P.B z) by simp]
    exact (norm_add_le ..).trans (add_le_add le_rfl
      (((p.scrubD - P.A).le_opNorm _).trans (by payfund [h.shape])))
  payfund [hz, hb]

lemma scaled : ‖P.B.comp p.scrubD‖ ≤ 2 := by
  have hb := norm_add_le (1 : Mat 3 3) (P.B * (p.scrubD - P.A))
  rw [mul_sub, BA, add_sub_cancel, norm_one] at hb
  refine hb.trans (add_le_add le_rfl ?_ |>.trans (show (1 : ℝ) + 1 ≤ 2 by norm_num))
  rw [← P.BA, ← mul_sub]
  payfund [h.backward, h.shape]

lemma vol : P.vol⁻¹ ≤ p.tierBudget 190003 := by payfund [P.vol_lower, h.backward]

lemma axis (i) : ‖P.B (unitVec i)‖ ≤ 2 * p.scrubRate i := by
  have hb := (P.B.comp p.scrubD).le_opNorm (unitVec i)
  rw [ContinuousLinearMap.comp_apply, p.scrubD_axis, map_smul, norm_smul, norm_unitVec] at hb
  payfund [hb, h.scaled]

lemma wash_pd (i) : Wash (partialDeriv i (P.law p)) p.mist (p.tierBudget 158000 * p.scrubRate i) where
  smooth := contDiff_partialDeriv (P.law_smooth p) i (by simp)
  supp := (tsupport_partialDeriv_subset i).trans h.fits.wash.supp
  l1 := by
    have hs : Function.support (fun w => |partialDeriv i (P.law p) w|) ⊆ P.point '' disk p :=
      fun w hw => P.support p (tsupport_partialDeriv_subset i (subset_tsupport _
        (mt abs_eq_zero.mpr hw)))
    rw [integral_disk p hs]
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    refine le_trans (norm_integral_closedBall_le
      (C := p.tierBudget 156003 * p.scrubRate i) (by payfund []) (fun z _ => ?_))
      (by payfund [])
    rw [partialDeriv, P.grad, label_point, ContinuousLinearMap.comp_apply]
    payfund [P.grad_bound p z, h.axis i]

lemma fine : Fine p (P.law p) where
  jet k := by
    intro y _
    have hj := P.plot p k (ContinuousLinearMap.id ℝ R3) 0 y
      (s := (p.tierBudget 196000)⁻¹) (by simpa using show ‖P.B‖ * _ ≤ _ from by payfund [h.backward])
    simp only [ContinuousLinearMap.id_apply, zero_add] at hj
    exact hj.weaken (by payfund [h.vol])
  scaled k y :=
    (P.plot p k _ y 0 (by payfund [h.scaled])).weaken (by payfund [h.vol])
  smooths := by
    intro E _ _ k f x H hf hb
    have hC : p.tierBudget 156003 * H ≤ p.tierBudget 158000 * H := by
      payfund [hb x (mem_ball_self (by payfund []))]
    have hj := h.fits.plot k (ContinuousLinearMap.id ℝ R3) 0 x
      (s := (p.tierBudget 196000)⁻¹) (by simpa using show ‖P.B‖ * _ ≤ _ from by payfund [h.backward])
      (f := f) (H := H)
    simp only [ContinuousLinearMap.id_apply, zero_add] at hj
    exact (hj hf hb).weaken hC
  wash_pd := h.wash_pd

variable {Q : Frame}

/-- Comparing densities is particularly easy in one order (upper bound
for the one with larger volume); no need to estimate volume difference.
By normalization this will suffice. -/
lemma upper (h' : Q.Pristine p) (hv : Q.vol ≤ P.vol) (w) :
    P.law p w - Q.law p w ≤ p.T ^ (-0.94 : ℝ) := by
  by_cases hw : w ∈ tsupport (P.law p)
  · obtain ⟨z, hz, rfl⟩ := P.support p hw
    have hh : P.law p (P.point z) ≤ Q.law p (Q.point z) := by
      rw [law_point, law_point]
      exact div_le_div_of_nonneg_left (p.snow_nonneg z) Q.vol_pos hv
    have hm (x) : ‖fderiv ℝ (Q.law p) x‖ ≤ p.tierBudget 197000 :=
      ((h'.fine.jet 1 _ (mem_univ x)).fderiv_le (by payfund []) le_rfl).trans (by payfund [])
    have hl := convex_univ (𝕜 := ℝ) (E := R3) |>.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (Q.law_smooth p).differentiable (by simp) x)
      (fun x _ => hm x) (mem_univ (P.point z)) (mem_univ (Q.point z))
    refine (sub_le_sub_right hh _).trans ((le_abs_self _).trans (hl.trans ?_))
    have hq : ‖Q.A - P.A‖ ≤ 2 * p.T ^ (-0.95 : ℝ) := by
      rw [← sub_sub_sub_cancel_left P.A Q.A p.scrubD]
      payfund [h.shape, h'.shape]
    rw [point, point, sub_sub_sub_comm, ← sub_apply]
    payfund [hq, h.shift, h'.shift, mem_closedBall_zero_iff.mp hz]
  · rw [image_eq_zero_of_notMem_tsupport hw]
    exact (sub_nonpos.mpr (Q.law_nonneg p _)).trans (by payfund [])

lemma overlap (h' : Q.Pristine p) :
    tsupport (P.law p - Q.law p) ⊆ ball 0 p.mist :=
  (tsupport_sub _ _).trans (union_subset h.fits.wash.supp h'.fits.wash.supp)

lemma close_of_le (h' : Q.Pristine p) (hv : Q.vol ≤ P.vol) :
    ∫ w, |P.law p w - Q.law p w| ≤ p.T ^ (-0.9 : ℝ) := by
  let f := P.law p - Q.law p
  let B := closedBall (0 : R3) p.mist
  have hi := h.fits.wash.integrable
  have hi' := h'.fits.wash.integrable
  have he : ∫ w, f w = 0 := by
    change ∫ w, P.law p w - Q.law p w = 0
    rw [integral_sub hi hi', law_mass, law_mass, sub_self]
  have hf : Integrable f := hi.sub hi'
  calc
    _ = ∫ w, |f w| + f w := by rw [integral_add hf.abs hf, he, add_zero]; rfl
    _ = ∫ w in B, |f w| + f w := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
      have hz : w ∉ tsupport f := fun hz => hw (ball_subset_closedBall (h.overlap h' hz))
      simp [image_eq_zero_of_notMem_tsupport hz]
    _ ≤ _ := by
      apply le_trans (le_abs_self _)
      rw [← Real.norm_eq_abs]
      refine (norm_integral_closedBall_le (by payfund [])
        (C := 2 * p.T ^ (-0.94 : ℝ)) fun w _ => ?_).trans ?_
      · have hu : f w ≤ _ := h.upper h' hv w
        have hh : 0 ≤ p.T ^ (-0.94 : ℝ) := by payfund []
        rw [Real.norm_eq_abs]
        exact abs_le.mpr (by cases abs_cases (f w) <;> constructor <;> linarith)
      · payfund []

lemma close (h' : Q.Pristine p) :
    Wash (P.law p - Q.law p) p.mist (p.T ^ (-0.9 : ℝ)) where
  smooth := (P.law_smooth p).sub (Q.law_smooth p)
  supp := h.overlap h'
  l1 := by
    rcases le_total Q.vol P.vol with hv | hv
    · exact h.close_of_le h' hv
    · simp only [Pi.sub_apply, abs_sub_comm (P.law p _)]
      exact h'.close_of_le h hv

lemma scrub : Wash (P.law p - p.washK) p.mist (p.T ^ (-0.9 : ℝ)) :=
  ideal_law p ▸ h.close (pristine_ideal p)

end Pristine
end Frame

lemma _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets.scrub_nonneg
    (x) : 0 ≤ p.washK x :=
  ideal_law p ▸ (idealFrame p).law_nonneg p x

lemma _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets.scrub_mass
    : ∫ w, p.washK w = 1 :=
  ideal_law p ▸ (idealFrame p).law_mass p

lemma _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets.scrub_wash
    : Wash p.washK p.mist 1 :=
  ideal_law p ▸ (Frame.pristine_ideal p).fits.wash

lemma _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets.scrub_supp
    (i) {x} (hx : x ∈ tsupport p.washK) :
    |x i| ≤ p.tierBudget 156001 / p.scrubRate i := by
  rw [← ideal_law] at hx
  obtain ⟨z, hz, rfl⟩ := (idealFrame p).support p hx
  change |(p.scrubD z - 0) i| ≤ _
  rw [sub_zero, TierBudgets.scrubD, matDiag_apply, abs_mul]
  payfund [PiLp.norm_apply_le z i, mem_closedBall_zero_iff.mp hz]

lemma _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets.scrub_fine
    : Fine p p.washK :=
  ideal_law p ▸ (Frame.pristine_ideal p).fine

/-! ### Calibration: Y heat -/

namespace Frame.White

variable {P : Frame}

lemma heat (h : P.White) (hfits : P.Fits p p.mist) (hd : ‖P.d‖ ≤ p.T ^ (-0.95 : ℝ))
    (hc : ‖P.cov - p.mistY ^ 2‖ ≤ p.V ^ (-0.01 : ℝ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} {x L} (hL : 0 ≤ L)
    (hf : ∀ y ∈ ball x p.mist, ∀ z ∈ ball x p.mist, ‖f y - f z‖ ≤ L * ‖y - z‖) :
    ‖act (P.law p) f x - p.heatY f x‖ ≤ p.T ^ (-0.9 : ℝ) * L := by
  have hcf : ContinuousOn f (ball x p.mist) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL⟩) ?_).continuousOn
    simp only [dist_eq_norm]
    exact hf
  have hz : tsupport p.snow ⊆ disk p := p.snow_wash.supp.trans ball_subset_closedBall
  have ha : MapsTo (fun w => x + P.point w) (tsupport p.snow) (ball x p.mist) := by
    intro _ hw; simpa using hfits (hz hw)
  have hb : MapsTo (fun w => x + p.mistY w) (tsupport p.snow) (ball x p.mist) := by
    intro _ hw; simpa using p.mistY_small hw
  have hy : ‖P.A - p.mistY‖ ≤ p.V ^ (-0.004 : ℝ) :=
    h.diagonal p (fun _ => by split <;> payfund []) hc
  rw [P.act_eq, TierBudgets.heatY]
  rw [← integral_sub]
  · simp_rw [← smul_sub]
    rw [← one_mul (p.T ^ (-0.9 : ℝ) * L)]
    apply p.snow_wash.norm_integral (by payfund [hL])
    intro z hz'
    refine (hf _ (ha hz') _ (hb hz')).trans ?_
    rw [add_sub_add_left_eq_sub, point, sub_right_comm, ← sub_apply]
    payfund [hd, hL, hy, mem_closedBall_zero_iff.mp (hz hz')]
  · exact p.snow_wash.integrable_smul (hcf.comp (continuousOn_const.add
      P.point_cont.continuousOn) ha)
  · exact p.snow_wash.integrable_smul (hcf.comp (continuousOn_const.add
      p.mistY.continuous.continuousOn) hb)

end Frame.White

end VorticityPreparation.LayerGeneration.Purify.PM

end

end OAI.MathematicalPhysics.NavierStokes
