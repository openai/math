module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import Mathlib.MeasureTheory.Function.Jacobian -- internal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff -- internal
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace -- internal
import Mathlib.MeasureTheory.Group.Integral

-- internal

/-!
# Pullback hypotheses, and affine scaling

`HPull` is the geometric input to pull back in L² (with controlled
operator norm) and to prove a weak chain rule with no assumptions on
the domains (`Chain` module). We give a determinant criterion, and
work out the affine special case here, by direct change of variables
for test functions and an explicit formula for a weak jet.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {d e n : ℕ} {E : Type} [NormedAddCommGroup E]
  {s : Set (X d)} {t : Set (X e)} {φ : X d → X e} {f : X e → E} {J : ℝ}

/-- C¹ interior pullback with volume bound. -/
structure HPull (s : Set (X d)) (φ : X d → X e) (t : Set (X e)) (J : ℝ) : Prop where
  nonneg : 0 ≤ J
  maps : MapsTo φ (interior s) (interior t)
  c1 : COn 1 φ (interior s)
  bound : Measure.map φ (volIn s) ≤ ENNReal.ofReal J • volIn t

variable {u : Set (X d)}

-- begin internal

private lemma det_iff (L : X d →L[ℝ] X d) : L.det ≠ 0 ↔ Function.Injective L := by
  change LinearMap.det L.toLinearMap ≠ 0 ↔ _
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  rfl

-- end internal

/-- Convenient criterion in the equal-dimensional case. -/
lemma hPull_of_det {g : X d → X d}
    (hm : MapsTo g (interior s) u) (hi : InjOn g (interior s))
    (hc : COn 1 g (interior s)) (hJ : 0 ≤ J)
    (hd : ∀ x ∈ interior s, 1 ≤ J * |(fderiv ℝ g x).det|) :
    HPull s g u J := /-impl-/ by
  have hD (x) (hx : x ∈ interior s) := (hc x hx).hasStrictFDerivAt (by simp)
  have hm' : MapsTo g (interior s) (interior u) := by
    intro x hx
    have hi' : Function.Injective (fderiv ℝ g x) := (det_iff _).mp (by
      intro hz
      apply not_le.mpr (zero_lt_one' ℝ)
      simpa [hz] using hd x hx)
    rw [mem_interior_iff_mem_nhds, ← (hD x hx).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi'))]
    exact mem_map.mpr (mem_of_superset (isOpen_interior.mem_nhds hx) hm)
  refine ⟨hJ, hm', hc, Measure.le_iff.mpr fun A hA => ?_⟩
  have hs := (isOpen_interior (s := s)).measurableSet
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_map' ((measurable_one.indicator hA).aemeasurable)
      (hc.continuousOn.aemeasurable hs), lintegral_smul_measure, smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_right (lintegral_mono' (Measure.restrict_mono
    hm'.image_subset le_rfl) le_rfl) _)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun x hx => (hD x hx).hasFDerivAt.hasFDerivWithinAt) hi,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_restrict_mem hs).mono fun x hx => ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hJ]
  exact le_mul_of_one_le_left bot_le (by simpa using ENNReal.ofReal_le_ofReal (hd x hx))

lemma HPull.aemeasurable (h : HPull s φ t J) : AEMeasurable φ (volIn s) := /-impl-/
  h.c1.continuousOn.aemeasurable isOpen_interior.measurableSet

lemma HPull.ae (h : HPull s φ t J) {p : X e → Prop} (hp : ∀ᵐ y ∂volIn t, p y) :
    ∀ᵐ x ∂volIn s, p (φ x) := /-impl-/ by
  apply ae_of_ae_map h.aemeasurable
  exact ae_mono h.bound (Measure.ae_smul_measure hp _)

lemma HPull.lp (h : HPull s φ t J) (hf : MemLp f 2 (volIn t)) :
    MemLp (f ∘ φ) 2 (volIn s) := /-impl-/
  (hf.of_measure_le_smul ENNReal.ofReal_ne_top h.bound).comp_of_map h.aemeasurable

lemma HPull.lpNorm_le (h : HPull s φ t J) (hf : MemLp f 2 (volIn t)) :
    lpNorm (f ∘ φ) 2 (volIn s) ≤ Real.sqrt J * lpNorm f 2 (volIn t) := /-impl-/ by
  have hf' := hf.smul_measure (c := ENNReal.ofReal J) ENNReal.ofReal_ne_top
  rw [← norm2_eq_lpNorm (h.lp hf).aestronglyMeasurable, ← norm2_eq_lpNorm hf.aestronglyMeasurable,
    Function.comp_def, ← norm2_map h.aemeasurable (hf'.mono_measure h.bound).aestronglyMeasurable]
  refine (norm2_mono_measure h.bound hf').trans_eq ?_
  rw [norm2_smul_measure, ENNReal.toReal_ofReal h.nonneg]

lemma HPull.mono (h : HPull s φ t J) {v : Set (X e)} (hu : u ⊆ s)
    (hm : MapsTo φ (interior u) (interior v)) :
    HPull u φ v J := /-impl-/ by
  have hus := interior_mono hu
  have hc : COn 1 φ (interior u) := fun x hx => h.c1 x (hus hx)
  refine ⟨h.nonneg, hm, hc, Measure.le_iff.mpr (fun A hA => ?_)⟩
  have hf := hc.continuousOn.aemeasurable (μ := volume) isOpen_interior.measurableSet
  have hB := h.bound (A ∩ interior v)
  rw [Measure.map_apply_of_aemeasurable hf hA, Measure.smul_apply]
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable (hA.inter isOpen_interior.measurableSet),
    Measure.smul_apply] at hB
  simp only [volIn, Measure.restrict_apply' isOpen_interior.measurableSet, smul_eq_mul] at hB ⊢
  refine (measure_mono ?_).trans (hB.trans (mul_le_mul_right (measure_mono inter_subset_left) _))
  exact fun x hx => ⟨⟨hx.1, hm hx.2⟩, hus hx.2⟩

lemma exists_local_hPull {g : X d → X d} {x : X d}
    (hc : CAt 1 g x) (hi : Function.Injective (fderiv ℝ g x)) (hu : u ∈ 𝓝 (g x)) :
    ∃ s ∈ 𝓝 x, ∃ J, HPull s g u J := /-impl-/ by
  have hdet := (det_iff _).mpr hi
  let L := (fderiv ℝ g x).toContinuousLinearEquivOfDetNeZero hdet
  have hs : HasStrictFDerivAt g (L : X d →L[ℝ] X d) x := hc.hasStrictFDerivAt (by simp)
  let D y := |(fderiv ℝ g y).det|
  have hx : 0 < D x := abs_pos.mpr hdet
  have hD : ContinuousAt D x :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hc.continuousAt_fderiv (by simp))).abs
  have hv := hs.eventually_left_inverse.and ((hc.eventually (by simp)).and
    ((hc.continuousAt.eventually_mem hu).and
      (hD.eventually (le_mem_nhds (half_lt_self hx)))))
  refine ⟨_, hv, (D x / 2)⁻¹, hPull_of_det
    (fun _ hy => (interior_subset hy).2.2.1)
    (LeftInvOn.injOn (fun _ hy => (interior_subset hy).1))
    (fun _ hy => (interior_subset hy).2.1)
    (by positivity) (fun y hy => ?_)⟩
  rw [le_inv_mul_iff₀ (half_pos hx), mul_one]
  exact (interior_subset hy).2.2.2

-- begin internal

private lemma deriv_affine (a : ℝ) (b x : X d) :
    HasFDerivAt (fun y => a • y + b) (a • ContinuousLinearMap.id ℝ (X d)) x :=
  ((hasFDerivAt_id _).const_smul a).add_const _

-- end internal

variable {a : ℝ} {b : X d}

lemma hPull_affine (ha : a ≠ 0) (hm : MapsTo (fun x => a • x + b) (interior s) u) :
    HPull s (fun x => a • x + b) u (|a|⁻¹ ^ d) := /-impl-/ by
  refine hPull_of_det hm
    (fun _ _ _ _ e => smul_right_injective _ ha (add_right_cancel e))
    (fun _ _ => (contDiff_id.const_smul a |>.add contDiff_const).contDiffAt)
    (by positivity) fun x _ => ?_
  rw [(deriv_affine a b x).fderiv]
  change _ ≤ _ * |LinearMap.det (a • (LinearMap.id : X d →ₗ[ℝ] X d))|
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow]
  have hd : Module.finrank ℝ (X d) = d := by simp [X]
  rw [hd, ← mul_pow, inv_mul_cancel₀ (abs_ne_zero.mpr ha), one_pow]

-- begin internal

private lemma maps_zero (h : MapsTo (fun x => a • x) s u) :
    MapsTo (fun x => a • x + 0) s u := by
  simpa only [add_zero] using h

-- end internal

lemma hPull_dilate (ha : a ≠ 0) (hm : MapsTo (fun x => a • x) (interior s) u) :
    HPull s (fun x => a • x) u (|a|⁻¹ ^ d) := /-impl-/ by
  simpa only [add_zero] using hPull_affine ha (maps_zero hm)

variable [NormedSpace ℝ E] {g : X d → E}

lemma integral_affine (g : X d → E) (a : ℝ) (b : X d) :
    (∫ x, g (a • x + b)) = (|a|⁻¹ ^ d) • ∫ x, g x := /-impl-/ by
  simpa [X, integral_add_right_eq_self, abs_pow] using
    Measure.integral_comp_smul volume (fun x => g (x+b)) a

-- begin internal

private lemma factor_test (ha : a ≠ 0)
    (hm : MapsTo (fun x => a • x + b) (interior s) u)
    {φ} (ht : WTest s φ) :
    ∃ ψ, WTest u ψ ∧ φ = fun x => ψ (a • x + b) := by
  let A x := a • x + b
  let B y := a⁻¹ • (y - b)
  have hBA (x) : B (A x) = x := by simp [B, A, inv_smul_smul₀ ha]
  have hAB (y) : A (B y) = y := by simp [B, A, smul_inv_smul₀ ha]
  have hk := ht.compact.image (show Continuous A from continuous_iff_continuousAt.mpr
    fun x => (deriv_affine a b x).continuousAt)
  have hs : tsupport (φ ∘ B) ⊆ A '' tsupport φ :=
    closure_minimal (fun y hy => ⟨_, subset_tsupport φ (show φ (B y) ≠ 0 from hy), hAB y⟩)
      hk.isClosed
  exact ⟨_, ⟨ht.smooth.comp ((contDiff_id.sub contDiff_const).const_smul a⁻¹),
    hk.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (image_subset_iff.mpr (fun _ hx => (hPull_affine ha hm).maps (ht.supp hx)))⟩,
    funext fun x => congrArg φ (hBA x).symm⟩

private lemma wpd_affine {i : Fin d} {f : X d → E}
    (h : IsWpd u i f g) (ha : a ≠ 0)
    (hm : MapsTo (fun x => a • x + b) (interior s) u) (c : ℝ) :
    IsWpd s i (fun x => c • f (a • x + b)) (fun x => (c*a) • g (a • x + b)) := by
  refine .of_wtest (((hPull_affine ha hm).lp h.lp).const_smul (c*a)) fun φ hφ => ?_
  obtain ⟨ψ, ht, rfl⟩ := factor_test ha hm hφ
  have hp (x) : pd i (fun x => ψ (a • x + b)) x = a • pd i ψ (a • x + b) := by
    change pd i (ψ ∘ (fun x => a • x + b)) x = _
    rw [pd, (HasFDerivAt.comp x (ht.smooth.differentiable (by simp) _).hasFDerivAt
      (deriv_affine a b x)).fderiv]
    simp [pd]
  simp_rw [hp, smul_comm _ (c*a), smul_comm _ c, smul_assoc,
    ← mul_smul c a, integral_smul]
  rw [integral_affine (fun y => ψ y • g y) a b, integral_affine (fun y => pd i ψ y • f y) a b,
    h.test ht, smul_neg, smul_neg]

private lemma jet_affine (hg : MemH n g u) (ha : a ≠ 0)
    (hm : MapsTo (fun x => a • x + b) (interior s) u) :
    WJet n s (fun x => g (a • x + b))
      (fun w x => a ^ w.length • wpds u w g (a • x + b)) := by
  refine ⟨Eventually.of_forall (fun _ => by simp [wpds]),
    ((hPull_affine ha hm).lp hg.lp).const_smul _, fun w hw i => ?_⟩
  simpa only [List.length_cons, pow_succ] using wpd_affine (hg.deriv w hw i) ha hm (a^w.length)

-- end internal

variable [CompleteSpace E]

lemma MemH.affine (hg : MemH n g u) (ha : a ≠ 0)
    (hm : MapsTo (fun x => a • x + b) (interior s) u) :
    MemH n (fun x => g (a • x + b)) s := /-impl-/
  (jet_affine hg ha hm).mem

lemma HOn.affine (hg : HOn n g u) (ha : a ≠ 0)
    (hm : MapsTo (fun x => a • x + b) s u) :
    HOn n (fun x => g (a • x + b)) s := /-impl-/
  ⟨hg.mem.affine ha (fun _ hx => hm (interior_subset hx)),
    hg.continuousOn.comp (fun x _ => (deriv_affine a b x).continuousAt.continuousWithinAt) hm⟩

lemma MemH.ae_wpds_affine (hg : MemH n g u) (ha : a ≠ 0)
    (hm : MapsTo (fun x => a • x + b) (interior s) u)
    {w : List (Fin d)} (hw : w.length ≤ n) :
    wpds s w (fun x => g (a • x + b)) =ᵐ[volIn s]
      (fun x => a ^ w.length • wpds u w g (a • x + b)) := /-impl-/
  (jet_affine hg ha hm).ae hw

lemma MemH.norm_affine (hg : MemH n g u) (ha : a ≠ 0)
    (hm : MapsTo (fun x => a • x + b) (interior s) u) :
    hNorm n (fun x => g (a • x + b)) s ≤
      Real.sqrt (|a|⁻¹ ^ d) * max 1 |a| ^ n * hNorm n g u := /-impl-/ by
  refine (jet_affine hg ha hm).norm_le_mul (by positivity) fun w hw => ?_
  let k := wpds u w g
  let A x := a • x + b
  change lpNorm (a ^ w.length • (k ∘ A)) 2 (volIn s) ≤ _
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_pow,
    mul_comm _ (max 1 |a| ^ n), mul_assoc]
  exact mul_le_mul
    ((pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _).trans
      (pow_le_pow_right₀ (le_max_left ..) hw))
    ((hPull_affine ha hm).lpNorm_le (hg.lp_wpds hw)) lpNorm_nonneg (by positivity)

lemma MemH.dilate (hg : MemH n g u) (ha : a ≠ 0)
    (hm : MapsTo (fun x => a • x) (interior s) u) :
    MemH n (fun x => g (a • x)) s := /-impl-/ by
  simpa only [add_zero] using hg.affine ha (maps_zero hm)

lemma HOn.dilate (hg : HOn n g u) (ha : a ≠ 0)
    (hm : MapsTo (fun x => a • x) s u) :
    HOn n (fun x => g (a • x)) s := /-impl-/ by
  simpa only [add_zero] using hg.affine ha (maps_zero hm)

lemma MemH.ae_wpds_dilate (hg : MemH n g u) (ha : a ≠ 0)
    (hm : MapsTo (fun x => a • x) (interior s) u)
    {w : List (Fin d)} (hw : w.length ≤ n) :
    wpds s w (fun x => g (a • x)) =ᵐ[volIn s]
      (fun x => a ^ w.length • wpds u w g (a • x)) := /-impl-/ by
  simpa only [add_zero] using hg.ae_wpds_affine ha (maps_zero hm) hw

lemma MemH.norm_dilate (hg : MemH n g u) (ha : a ≠ 0)
    (hm : MapsTo (fun x => a • x) (interior s) u) :
    hNorm n (fun x => g (a • x)) s ≤
      Real.sqrt (|a|⁻¹ ^ d) * max 1 |a| ^ n * hNorm n g u := /-impl-/ by
  simpa only [add_zero] using hg.norm_affine ha (maps_zero hm)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
