module

public import OAI.Analysis.Calculus.JetBounds.Special
public import OAI.Analysis.Calculus.JetBounds.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import OAI.Analysis.Calculus.JetBounds.CompositionDifference
import Mathlib.MeasureTheory.Group.Integral

/-!
# Local mollification and jets

`mollify ε f` is the average of `f (x + ε • y)` against a fixed Gevrey mollifier
supported within unit distance of the origin. Two estimates:

* On rough (merely locally integrable) data: Gevrey order two, rate a universal
  constant times the inverse radius of mollification.
* On regular data: commutes with differentiation, preserves jet bounds, and
  approximation estimates in jet distance.
-/

open OAI.Analysis.Calculus.JointSpatial
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Set Filter Metric _root_.MeasureTheory Module
open scoped Topology ContDiff NormEstimates.FastNormed

namespace JetBounds

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (E) in
/-- Normalizing constant in `mollifier`. -/
def mollifierMass : ℝ := ∫ y : E, cutBall 0 (1 / 2) 1 y

def mollifier (y : E) : ℝ :=
  (mollifierMass E)⁻¹ * cutBall 0 (1 / 2) 1 y

def mollify (ε : ℝ) (f : E → F) (x : E) : F :=
  ∫ y, mollifier y • f (x + ε • y)

variable {x y : E} {ε : ℝ} {f g : E → F}

private theorem integ_cut : Integrable (cutBall (0 : E) (1 / 2) 1) :=
  contDiff_cutBall.continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_cutBall (by norm_num) (by norm_num))

private theorem vol_pos (hε : 0 < ε) : 0 < volume.real (closedBall x ε) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume x hε).ne' (measure_closedBall_lt_top ..).ne

variable (E) in
theorem mollifierMass_lower :
    volume.real (closedBall (0 : E) (1 / 2)) ≤ mollifierMass E := by
  refine le_trans ?_ (setIntegral_le_integral (s := closedBall (0 : E) (1 / 2)) integ_cut
    (Eventually.of_forall fun _ => cutBall_nonneg))
  rw [setIntegral_congr_fun measurableSet_closedBall (g := fun _ => 1)
    (fun _ hy => cutBall_one (by norm_num) hy), setIntegral_const, smul_eq_mul, mul_one]

variable (E) in
theorem mollifierMass_pos : 0 < mollifierMass E :=
  (vol_pos (by norm_num)).trans_le (mollifierMass_lower E)

theorem mollifier_nonneg (y : E) : 0 ≤ mollifier y :=
  mul_nonneg (inv_nonneg_of_nonneg (mollifierMass_pos E).le) cutBall_nonneg

theorem mollifier_eq_zero (hy : 1 ≤ ‖y‖) : mollifier y = 0 := by
  rw [mollifier, cutBall_zero (by norm_num) (by norm_num)
    (by rwa [dist_zero_right]), mul_zero]

theorem contDiff_mollifier : ContDiff ℝ ∞ (mollifier (E := E)) :=
  contDiff_const.mul contDiff_cutBall

theorem continuous_mollifier : Continuous (mollifier (E := E)) :=
  contDiff_mollifier.continuous

theorem integrable_mollifier : Integrable (mollifier (E := E)) :=
  integ_cut.const_mul _

theorem integral_mollifier : (∫ y : E, mollifier y) = 1 := by
  unfold mollifier
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (mollifierMass_pos E).ne'

private theorem on_unit {y : E} (hy : y ∉ closedBall (0 : E) 1) : mollifier y = 0 :=
  mollifier_eq_zero (lt_of_not_ge (by simpa [mem_closedBall] using hy)).le

theorem integral_mollifier_unit : (∫ y in closedBall (0 : E) 1, mollifier y) = 1 :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => on_unit)).trans integral_mollifier

theorem mollify_unit (ε : ℝ) (f : E → F) (x : E) :
    mollify ε f x = ∫ y in closedBall (0 : E) 1, mollifier y • f (x + ε • y) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hy => by rw [on_unit hy, zero_smul])).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem shift_mem (hε : 0 ≤ ε) (hy : y ∈ closedBall (0 : E) 1) :
    x + ε • y ∈ closedBall x ε := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]
  exact mul_le_of_le_one_right hε (by simpa [mem_closedBall] using hy)

theorem mollify_congr (hε : 0 ≤ ε) (h : EqOn f g (closedBall x ε)) :
    mollify ε f x = mollify ε g x := by
  rw [mollify_unit, mollify_unit]
  refine setIntegral_congr_fun measurableSet_closedBall (fun y hy => ?_)
  rw [h (shift_mem hε hy)]

theorem mollify_const [CompleteSpace F] (ε : ℝ) (b : F) :
    mollify ε (fun _ : E => b) = (fun _ => b) := by
  funext x
  rw [mollify, integral_smul_const, integral_mollifier, one_smul]

theorem mollify_translate (ε : ℝ) (f : E → F) (a x : E) :
    mollify ε f (x + a) = mollify ε (fun y => f (y + a)) x := by
  simp only [mollify, add_right_comm x a]

theorem norm_mollify_le {A : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ y ∈ closedBall x ε, ‖f y‖ ≤ A) :
    ‖mollify ε f x‖ ≤ A := by
  rw [mollify_unit]
  refine (norm_integral_le_of_norm_le (integrable_mollifier.integrableOn.mul_const A) ?_).trans ?_
  · refine (ae_restrict_mem measurableSet_closedBall).mono fun p hp => ?_
    rw [norm_smul, Real.norm_of_nonneg (mollifier_nonneg p)]
    exact mul_le_mul_of_nonneg_left (hb _ (shift_mem hε hp)) (mollifier_nonneg p)
  · rw [integral_mul_const, integral_mollifier_unit, one_mul]

/-! ## As an integral kernel. Linearity -/

def mollifyK (ε : ℝ) (x y : E) : ℝ :=
  (ε ^ finrank ℝ E)⁻¹ * mollifier (ε⁻¹ • (y - x))

theorem mollifyK_zero (hε : 0 < ε) (hy : ε ≤ dist y x) : mollifyK ε x y = 0 := by
  rw [mollifyK, mollifier_eq_zero, mul_zero]
  rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg_of_nonneg hε.le), le_inv_mul_iff₀ hε,
    mul_one, ← dist_eq_norm]

theorem mollifyK_continuous (ε : ℝ) : Continuous (fun p : E × E => mollifyK ε p.1 p.2) :=
  continuous_const.mul (continuous_mollifier.comp
    ((continuous_snd.sub continuous_fst).const_smul _))

theorem mollify_eq (hε : 0 < ε) (f : E → F) (x : E) :
    mollify ε f x = ∫ y, mollifyK ε x y • f y := by
  simp only [mollifyK, mul_smul]
  rw [integral_smul, ← integral_add_left_eq_self _ x,
    ← Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hε.le)]
  simp only [add_sub_cancel_left, inv_smul_smul₀ hε.ne', mollify]

private theorem integ (hε : 0 < ε) (hf : LocallyIntegrable f volume) (x : E) :
    Integrable (fun y => mollifyK ε x y • f y) := by
  apply hf.integrable_smul_left_of_hasCompactSupport
  · simpa only [Function.comp_def, id_eq] using
      (mollifyK_continuous (E := E) ε).comp
        (continuous_const (y := x) |>.prodMk continuous_id)
  · refine (isCompact_closedBall x ε).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun _ hy => ?_) isClosed_closedBall)
    exact le_of_not_gt fun h => hy (mollifyK_zero hε h.le)

theorem mollify_add (hε : 0 < ε) (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) :
    mollify ε (f + g) = mollify ε f + mollify ε g := by
  funext x
  simp only [mollify_eq hε, Pi.add_apply, smul_add]
  exact integral_add (integ hε hf x) (integ hε hg x)

theorem mollify_smul (ε : ℝ) (f : E → F) (a : ℝ) :
    mollify ε (a • f) = a • mollify ε f := by
  funext x
  rw [Pi.smul_apply]
  unfold mollify
  rw [← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun _ => smul_comm _ a _)

theorem exists_linear_mollify (hε : 0 < ε) :
    ∃ L : (E → F) →ₗ[ℝ] E → F, ∀ f, LocallyIntegrable f volume → L f = mollify ε f := by
  let D : Submodule ℝ (E → F) := {
    carrier := {f | LocallyIntegrable f volume}
    add_mem' := fun hf hg => LocallyIntegrable.add hf hg
    zero_mem' := continuous_const.locallyIntegrable
    smul_mem' := fun a _ hf => LocallyIntegrable.smul hf a
  }
  let T : D →ₗ[ℝ] E → F := {
    toFun := fun v => mollify ε v
    map_add' := fun f g => mollify_add hε f.2 g.2
    map_smul' := fun a f => mollify_smul ε f.val a
  }
  obtain ⟨L, hL⟩ := T.exists_extend
  exact ⟨L, fun f hf => LinearMap.congr_fun hL ⟨f, hf⟩⟩

theorem mollify_sub_eq (hε : 0 < ε) (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) :
    mollify ε (f - g) = mollify ε f - mollify ε g := by
  rw [eq_sub_iff_add_eq, ← mollify_add hε (hf.sub hg) hg, sub_add_cancel]

/-- Mollification preserves a global Lipschitz constant. -/
theorem dist_mollify_lip {L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hl : ∀ s t, dist (f s) (f t) ≤ L * dist s t) (s t : E) :
    dist (mollify ε f s) (mollify ε f t) ≤ L * dist s t := by
  have c : Continuous f := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) hl).continuous
  have hj : LocallyIntegrable (fun y => f (y + (t - s))) volume :=
    (c.comp (continuous_id'.add continuous_const)).locallyIntegrable
  have h := mollify_translate ε f (t - s) s
  rw [add_sub_cancel] at h
  rw [dist_eq_norm, h, ← Pi.sub_apply, ← mollify_sub_eq hε c.locallyIntegrable hj]
  refine norm_mollify_le hε.le fun y _ => ?_
  rw [Pi.sub_apply, ← dist_eq_norm]
  simpa only [dist_self_add_right, ← dist_eq_norm_sub, dist_comm t s] using hl y (y + (t - s))

theorem norm_mollify_sub_const [CompleteSpace F] {M : ℝ} (hε : 0 < ε)
    (hf : LocallyIntegrable f volume) {c : F}
    (hb : ∀ t ∈ closedBall x ε, ‖f t - c‖ ≤ M) :
    ‖mollify ε f x - c‖ ≤ M := by
  have h := norm_mollify_le (f := f - fun _ => c) hε.le hb
  rwa [mollify_sub_eq hε hf continuous_const.locallyIntegrable, mollify_const] at h

/-! ## Smoothing of rough data -/

section Rough

variable {k : ℕ}

theorem jetAt_mollifier (y : E) :
    JetBoundAt k 2 (1 / 16384) mollifier y ((mollifierMass E)⁻¹ * 36) := by
  have h := (jetAt_cutBall (k := k) (x := y) (a := 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)).const_smul (mollifierMass E)⁻¹
  rw [Real.norm_of_nonneg (inv_nonneg_of_nonneg (mollifierMass_pos E).le),
    show (1 - (1 : ℝ) / 2) / 8192 = 1 / 16384 by norm_num] at h
  exact h

theorem jetAt_mollifyK (hε : 0 < ε) (x y : E) :
    JetBoundAt k 2 (ε / 16384) (fun z => mollifyK ε z y) x
      ((ε ^ finrank ℝ E)⁻¹ * ((mollifierMass E)⁻¹ * 36)) := by
  have hs : ContDiffAt ℝ k (fun z => y - z) x := contDiffAt_const.sub contDiffAt_id
  have h : JetBoundAt k 2 (ε / 16384) (fun z => mollifier (ε⁻¹ • (y - z))) x
      ((mollifierMass E)⁻¹ * 36) := by
    refine (jetAt_mollifier _).comp' (hs.const_smul _) ?_
    rw [jetSeminorm_const_smul _ hs, Real.norm_of_nonneg (by positivity : 0 ≤ ε⁻¹),
      inv_mul_le_iff₀ hε, mul_one_div]
    exact (jetSeminorm_const_sub contDiffAt_id _).trans_le (jetSeminorm_id_le (by positivity))
  have h' := h.const_smul (ε ^ finrank ℝ E)⁻¹
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (ε ^ finrank ℝ E)⁻¹)] at h'
  exact h'

/-- Local regularization on rough data. -/
theorem jetAt_mollify_L1 (hε : 0 < ε)
    (hi : IntegrableOn f (closedBall x (2 * ε)) volume) :
    JetBoundAt k 2 (ε / 16384) (mollify ε f) x
      ((ε ^ finrank ℝ E)⁻¹ * ((mollifierMass E)⁻¹ * 36) *
        ∫ y in closedBall x (2 * ε), ‖f y‖) := by
  let U := closedBall x (2 * ε)
  have he : mollify ε f =ᶠ[𝓝 x] (fun z => ∫ y in U, mollifyK ε z y • f y) := by
    filter_upwards [ball_mem_nhds x hε] with z hz
    rw [mollify_eq hε, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    rw [mollifyK_zero hε, zero_smul]
    have : 2 * ε < dist y z + ε :=
      ((lt_of_not_ge hy).trans_le (dist_triangle y z x)).trans (by gcongr; exact hz)
    linarith only [this]
  refine JetBoundAt.congr ?_ he
  rw [← integral_const_mul]
  refine jetOn_integral (f := fun y z => mollifyK ε z y • f y) isOpen_univ (by positivity)
    (hi.norm.const_mul _) (.of_forall fun y z _ =>
      (jetAt_mollifyK hε z y).smul (JetBoundAt.const (f y))) ?_ x trivial
  exact fun _ _ => ((mollifyK_continuous ε).comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable.smul hi.aestronglyMeasurable

theorem contDiff_mollify (hε : 0 < ε) (hi : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (mollify ε f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_infty.mpr fun _ =>
    (jetAt_mollify_L1 hε (hi.integrableOn_isCompact (isCompact_closedBall ..))).smooth

theorem jetAt_mollify_bounded {A : ℝ} (hε : 0 < ε)
    (hi : IntegrableOn f (closedBall x (2 * ε)) volume)
    (hb : ∀ y ∈ closedBall x (2 * ε), ‖f y‖ ≤ A) :
    JetBoundAt k 2 (ε / 16384) (mollify ε f) x (36 * 4 ^ finrank ℝ E * A) := by
  have hA := (norm_nonneg _).trans (hb x (mem_closedBall_self (by positivity)))
  have hm := mollifierMass_pos E
  have hvol : volume.real (closedBall x (2 * ε)) ≤
      ((4 * ε) ^ finrank ℝ E) * mollifierMass E := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mollifierMass_lower E) (by positivity))
    rw [Measure.addHaar_real_closedBall _ _ (by positivity),
      Measure.addHaar_real_closedBall _ _ (by norm_num),
      ← mul_assoc, ← mul_pow, show 4 * ε * (1 / 2) = 2 * ε by ring]
  have hint := setIntegral_mono_on hi.norm
    (integrableOn_const (measure_closedBall_lt_top ..).ne)
    measurableSet_closedBall hb
  rw [setIntegral_const, smul_eq_mul] at hint
  refine (jetAt_mollify_L1 hε hi).weaken ((mul_le_mul_of_nonneg_left
    (hint.trans (mul_le_mul_of_nonneg_right hvol hA)) (by positivity)).trans ?_)
  rw [mul_pow]
  apply le_of_eq
  field_simp

theorem jetOn_mollify_bounded {A : ℝ} (hε : 0 < ε) (hi : LocallyIntegrable f volume)
    (hb : ∀ y, ‖f y‖ ≤ A) :
    JetBoundOn k 2 (ε / 16384) (mollify ε f) univ (36 * 4 ^ finrank ℝ E * A) :=
  fun _ _ => jetAt_mollify_bounded hε
    (hi.integrableOn_isCompact (isCompact_closedBall ..)) (fun y _ => hb y)

end Rough

/-! ## On regular data -/

section Regular

variable {k : ℕ} {σ r A : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem add_mem (hε : 0 ≤ ε) (hy : y ∈ closedBall (0 : E) 1)
    {z : E} (hz : z ∈ closedBall x ε) :
    z + ε • y ∈ closedBall x (2 * ε) := by
  rw [two_mul]
  exact (dist_triangle _ z x).trans (add_le_add (shift_mem hε hy) hz)

theorem mollify_integralJetAt (hε : 0 < ε)
    (hf : ∀ z ∈ closedBall x (2 * ε), ContDiffAt ℝ k f z) :
    IntegralJetAt k (volume.restrict (closedBall (0 : E) 1))
      (fun y z => mollifier y • f (z + ε • y)) (mollify ε f) x := by
  rw [show mollify ε f = (fun z => ∫ y in closedBall (0 : E) 1,
    mollifier y • f (z + ε • y)) from funext (mollify_unit ε f)]
  refine SpatialContDiffOn.integralJetAt _ ?_ (isCompact_closedBall ..) (closedBall_mem_nhds x hε)
  refine (cxOn_param ((continuous_mollifier.comp continuous_fst).continuousOn)).smul ?_
  refine cxOn_of_contDiffAt fun p hp => ?_
  exact (hf _ (add_mem hε.le hp.1 hp.2)).comp p
    (contDiffAt_snd.add (contDiffAt_fst.const_smul _))

theorem iteratedFDeriv_mollify (hε : 0 < ε)
    (hf : ∀ z ∈ closedBall x (2 * ε), ContDiffAt ℝ k f z) :
    iteratedFDeriv ℝ k (mollify ε f) x = mollify ε (iteratedFDeriv ℝ k f) x := by
  rw [(mollify_integralJetAt hε hf).eq k le_rfl, mollify_unit]
  refine setIntegral_congr_fun measurableSet_closedBall (fun y hy => ?_)
  change iteratedFDeriv ℝ k (mollifier y • (fun z => f (z + ε • y))) x = _
  rw [iteratedFDeriv_const_smul_apply, iteratedFDeriv_comp_add_right]
  exact (hf _ (add_mem hε.le hy (mem_closedBall_self hε.le))).comp x
    (contDiffAt_id.add contDiffAt_const)

theorem fderiv_mollify (hε : 0 < ε)
    (hf : ∀ z ∈ closedBall x (2 * ε), ContDiffAt ℝ 1 f z) :
    fderiv ℝ (mollify ε f) x = mollify ε (fderiv ℝ f) x := by
  have hi := mollify_integralJetAt (k := 1) hε (by simpa using hf)
  rw [hi.deriv.2, mollify_unit]
  refine setIntegral_congr_fun measurableSet_closedBall (fun y hy => ?_)
  rw [fderiv_fun_const_smul, fderiv_comp_add_right]
  exact ((hf _ (add_mem hε.le hy (mem_closedBall_self hε.le))).comp x
    (contDiffAt_id.add contDiffAt_const)).differentiableAt one_ne_zero

private theorem unit_jetNorm [CompleteSpace F] (hg : ContDiffAt ℝ k g y) :
    IntegralJetAt k (volume.restrict (closedBall (0 : E) 1))
      (fun p z => mollifier p • g z) g y := by
  have he : (fun z => ∫ p in closedBall (0 : E) 1, mollifier p • g z) = g :=
    funext fun z => by rw [integral_smul_const, integral_mollifier_unit, one_smul]
  nth_rw 2 [← he]
  refine SpatialContDiffOn.integralJetAt _ ?_ (isCompact_closedBall ..)
    (show {z | ContDiffAt ℝ k g z} ∈ 𝓝 y from hg.eventually (by simp))
  exact (cxOn_param ((continuous_mollifier.comp continuous_fst).continuousOn)).smul
    (cxOn_space fun _ _ hp => hp.2)

theorem djet_mollify_le [CompleteSpace F] (hε : 0 < ε)
    (hf : ∀ z ∈ closedBall x (2 * ε), ContDiffAt ℝ k f z)
    (hg : ContDiffAt ℝ k g y)
    (hd : ∀ z ∈ closedBall x ε, djet k σ r f z g y ≤ A) :
    djet k σ r (mollify ε f) x g y ≤ A := by
  have hi := mollify_integralJetAt hε hf
  have hj := unit_jetNorm hg
  refine (hi.djet_le hj).trans ((setIntegral_mono_on (hi.int_djet hj)
    (integrable_mollifier.integrableOn.mul_const A) measurableSet_closedBall ?_).trans ?_)
  swap
  · rw [integral_mul_const, integral_mollifier_unit, one_mul]
  intro p hp
  let z := x + ε • p
  have hfz := hf z (add_mem hε.le hp (mem_closedBall_self hε.le))
  have hz : z ∈ closedBall x ε := shift_mem hε.le hp
  refine (djet_iff ?_ ?_).mpr ?_
  · exact (hfz.comp x (contDiffAt_id.add contDiffAt_const)).const_smul _
  · exact hg.const_smul _
  · have h := ((djet_iff hfz hg).mp (hd z hz)).const_smul (mollifier p)
    rw [Real.norm_of_nonneg (mollifier_nonneg p)] at h
    refine h.congr (Eventually.of_forall fun v => ?_)
    simp only [smul_sub, z, add_right_comm x v]

/-- Mollification preserves interior jet bounds. -/
theorem JetBoundOn.mollify_at (hε : 0 < ε) (hf : JetBoundOn k σ r f (closedBall x (2 * ε)) A) :
    JetBoundAt k σ r (mollify ε f) x A := by
  have hs := fun z hz => (hf z hz).smooth
  by_cases h : CompleteSpace F
  · refine ⟨(mollify_integralJetAt hε hs).smooth, ?_⟩
    simpa using djet_mollify_le (A := A) (σ := σ) (r := r) hε hs
      (show ContDiffAt ℝ k (fun _ => (0 : F)) x from contDiffAt_const)
      (fun z hz => by simpa using (hf z (closedBall_subset_closedBall (by linarith) hz)).le)
  · have : mollify ε f = fun _ => 0 := by funext; simp [mollify, integral, h]
    rw [this]
    exact JetBoundAt.zero.weaken (hf x (mem_closedBall_self (by positivity))).nonneg

theorem JetBoundOn.mollify_univ (hε : 0 < ε) (hf : JetBoundOn k σ r f univ A) :
    JetBoundOn k σ r (mollify ε f) univ A :=
  fun _ _ => (hf.subset (subset_univ _)).mollify_at hε

variable [CompleteSpace F]

theorem jetAt_sub_mollify (hε : 0 < ε)
    (hf : ∀ z ∈ closedBall x (2 * ε), ContDiffAt ℝ k f z)
    (hg : ContDiffAt ℝ k g x)
    (hd : ∀ z ∈ closedBall x ε, djet k σ r f z g x ≤ A) :
    JetBoundAt k σ r (g - mollify ε f) x A := by
  have hm := (mollify_integralJetAt hε hf).smooth
  refine ⟨hg.sub hm, ?_⟩
  exact (djet_eq_sub hg hm).ge.trans ((djet_comm ..).le.trans (djet_mollify_le hε hf hg hd))

namespace JetBoundOn

theorem residual (hr : 0 < r) (he : 0 < ε)
    (h : JetBoundOn (k + 1) σ r f (closedBall x (2 * ε)) A) :
    JetBoundAt k σ r (fun z => f z - mollify ε f z) x ((k + 1 : ℝ) ^ max 1 σ / r * A * ε) := by
  have hx := (h.order (Nat.le_succ k)) x (mem_closedBall_self (by positivity))
  refine jetAt_sub_mollify he (fun y hy => (h.order (Nat.le_succ k) y hy).smooth) hx.smooth ?_
  intro y hy
  have hA := hx.nonneg
  have hall := (convex_closedBall x (2 * ε)).segment_subset
    (mem_closedBall_self (by positivity)) (closedBall_subset_closedBall (by linarith only [he]) hy)
  exact ((h.subset hall).djet_mean hr).trans (mul_le_mul_of_nonneg_left hy (by positivity))

theorem mollify_error (hr : 0 < r) (he : 0 < ε) (h : JetBoundOn (k + 1) σ r f univ A) :
    JetBoundOn k σ r (mollify ε f - f) univ ((k + 1 : ℝ) ^ max 1 σ / r * A * ε) := by
  rw [← neg_sub]
  intro x _
  exact ((h.subset (subset_univ _)).residual hr he).neg

theorem eventually_mollify_error (hr : 0 < r) (he : 0 < ε) (h : JetBoundOn (k + 1) σ r f univ A) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), JetBoundOn k σ r (mollify δ f - f) univ ε := by
  have t : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have t' := t.const_mul ((k + 1 : ℝ) ^ max 1 σ / r * A)
  rw [mul_zero] at t'
  filter_upwards [self_mem_nhdsWithin, t'.eventually (ge_mem_nhds he)] with δ hd hb
  exact (h.mollify_error hr hd).weaken hb

end JetBoundOn
end Regular

end JetBounds

end

end OAI.Analysis.Calculus
