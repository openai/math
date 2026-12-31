module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Localized change of variables

A cutoff and a diffeomorphism near its support give a
pullback operator on the torus (periodize after pullback
and cutoff). We identify the adjoint, prove a Schur
bound in L², and obtain boundedness at all Sobolev orders
by differentiation, duality and interpolation.

Part of the Fourier foundations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter
open scoped Topology ComplexConjugate

open MeasureTheory
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

variable {n : ℕ} {φ ψ : V n → V n} {η : V n → ℝ}
  {U W : Set (V n)} {m : ℕ∞ω} {x : V n}

/-- Admissible localized pullback with `m` derivatives. -/
structure MaskChange (m : ℕ∞ω) (U W : Set (V n)) (φ ψ : V n → V n) (η : V n → ℝ) : Prop where
  open_source : IsOpen U
  open_target : IsOpen W
  map : Set.MapsTo φ U W
  inv_map : Set.MapsTo ψ W U
  left : Set.LeftInvOn ψ φ U
  right : Set.RightInvOn ψ φ W
  smooth : ContDiffOn ℝ (m+1) φ U
  inv_smooth : ContDiffOn ℝ (m+1) ψ W
  mask : ContDiff ℝ m η
  compact : HasCompactSupport η
  sub : tsupport η ⊆ U

def adjMask (W : Set (V n)) (ψ : V n → V n) (η : V n → ℝ) : V n → ℝ :=
  W.indicator fun y => |(jacmat ψ y).det| * η (ψ y)

def pullMask {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : V n → V n) (η : V n → ℝ) (f : V n → E) : V n → E :=
  periodSum fun x => η x • f (φ x)

def pullMaskK (φ : V n → V n) (η : V n → ℝ) : Op (Λ n) (Λ n) :=
  scalarK fun k l => analyze (pullMask φ η (osc l)) k

theorem mat_pullMaskK (φ : V n → V n) (η : V n → ℝ) (k l) :
    mat (pullMaskK φ η) k l = analyze (pullMask φ η (osc l)) k :=
  mat_scalarK _ _ _

theorem byRows_pullMaskK {w : Wt (Λ n)} : ByRows w (pullMaskK φ η) :=
  (produces_scalarK _).byRows

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace MaskChange
open SmoothBranching.Extensions

/-! ## Geometry -/

private theorem smooth_of_support {f : V n → E} (h : tsupport f ⊆ U)
    (hf : ∀ x ∈ U, ContDiffAt ℝ m f x) : ContDiff ℝ m f := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport f
  · exact hf x (h hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

private theorem smooth_abs {f : V n → ℝ} (hf : ContDiffAt ℝ m f x) (h : f x ≠ 0) :
    ContDiffAt ℝ m (fun y => |f y|) x := by
  rcases h.lt_or_gt with hn | hp
  · exact hf.neg.congr_of_eventuallyEq ((hf.continuousAt.eventually (gt_mem_nhds hn)).mono
      fun _ hy => abs_of_neg hy)
  · exact hf.congr_of_eventuallyEq ((hf.continuousAt.eventually (lt_mem_nhds hp)).mono
      fun _ hy => abs_of_pos hy)

variable (h : MaskChange m U W φ ψ η)
include h

theorem of_le {l : ℕ∞ω} (hl : l ≤ m) : MaskChange l U W φ ψ η where
  smooth := h.smooth.of_le (by gcongr)
  inv_smooth := h.inv_smooth.of_le (by gcongr)
  mask := h.mask.of_le hl
  __ := h

theorem base : MaskChange 0 U W φ ψ η := h.of_le (by simp)

theorem support : Function.support η ⊆ U :=
  subset_closure.trans h.sub

theorem smoothAt (hx : x ∈ U) : ContDiffAt ℝ (m+1) φ x :=
  h.smooth.contDiffAt (h.open_source.mem_nhds hx)

theorem inv_smoothAt (hx : x ∈ W) : ContDiffAt ℝ (m+1) ψ x :=
  h.inv_smooth.contDiffAt (h.open_target.mem_nhds hx)

theorem diff (hx : x ∈ U) : DifferentiableAt ℝ φ x :=
  (h.smoothAt hx).differentiableAt (by simp)

theorem inv_diff (hx : x ∈ W) : DifferentiableAt ℝ ψ x :=
  (h.inv_smoothAt hx).differentiableAt (by simp)

theorem det_mul (hx : x ∈ W) :
    (jacmat φ (ψ x)).det * (jacmat ψ x).det = 1 := by
  have e : φ ∘ ψ =ᶠ[𝓝 x] id := (h.open_target.eventually_mem hx).mono fun _ hy => h.right hy
  rw [← Matrix.det_mul, ← jacmat_comp (h.diff (h.inv_map hx)) (h.inv_diff hx),
    e.jacmat_eq, jacmat_id, Matrix.det_one]

theorem det_ne (hx : x ∈ W) : (jacmat ψ x).det ≠ 0 :=
  right_ne_zero_of_mul_eq_one (h.det_mul hx)

theorem adj_apply (hx : x ∈ U) :
    adjMask W ψ η (φ x) = |(jacmat ψ (φ x)).det| * η x := by
  rw [adjMask, Set.indicator_of_mem (h.map hx), h.left hx]

theorem support_adj : Function.support (adjMask W ψ η) = φ '' Function.support η := by
  apply Set.Subset.antisymm
  · intro y hy
    change adjMask W ψ η y ≠ 0 at hy
    unfold adjMask at hy
    by_cases hy' : y ∈ W
    · rw [Set.indicator_of_mem hy'] at hy
      exact ⟨ψ y, right_ne_zero_of_mul hy, h.right hy'⟩
    · exact (hy (Set.indicator_of_notMem hy' _)).elim
  · rintro _ ⟨x,hx,rfl⟩
    change adjMask W ψ η (φ x) ≠ 0
    rw [h.adj_apply (h.support hx)]
    exact mul_ne_zero (abs_ne_zero.mpr (h.det_ne (h.map (h.support hx)))) hx

theorem adj_adj : adjMask U φ (adjMask W ψ η) = η := by
  funext y
  by_cases hy : y ∈ U
  · have e := h.det_mul (h.map hy)
    rw [h.left hy] at e
    rw [adjMask, Set.indicator_of_mem hy, h.adj_apply hy, ← mul_assoc, ← abs_mul, e, abs_one,
      one_mul]
  · rw [adjMask, Set.indicator_of_notMem hy]
    exact Eq.symm (not_ne_iff.mp (fun hn => hy (h.support hn)))

theorem dual : MaskChange m W U ψ φ (adjMask W ψ η) := by
  have compact := h.compact.isCompact.image_of_continuousOn (h.smooth.continuousOn.mono h.sub)
  have supp : Function.support (adjMask W ψ η) ⊆ φ '' tsupport η := by
    rw [h.support_adj]
    exact Set.image_mono subset_closure
  have sub : tsupport (adjMask W ψ η) ⊆ W :=
    (closure_minimal supp compact.isClosed).trans (h.map.mono_left h.sub).image_subset
  refine ⟨h.open_target, h.open_source, h.inv_map, h.map, h.right, h.left, h.inv_smooth, h.smooth,
    smooth_of_support sub (fun x hx => ?_), .of_support_subset_isCompact compact supp, sub⟩
  have jac := smooth_abs ((h.inv_smoothAt hx).jacmat le_rfl).matrix_det (h.det_ne hx)
  exact (jac.mul (h.mask.comp_contDiffAt x ((h.inv_smoothAt hx).of_le (by simp)))).congr_of_eventuallyEq
    ((h.open_target.eventually_mem hx).mono fun _ hy => Set.indicator_of_mem hy _)

variable {f : V n → E} {g : V n → F}

theorem compact_mul (g : V n → E) : HasCompactSupport (fun x => η x • g x) :=
  h.compact.smul_right (f' := g)

theorem smooth_mul {g : V n → E} (hg : ∀ x ∈ U, ContDiffAt ℝ m g x) :
    ContDiff ℝ m (fun x => η x • g x) :=
  smooth_of_support ((tsupport_smul_subset_left _ _).trans h.sub)
    fun x hx => h.mask.contDiffAt.smul (hg x hx)

theorem smooth_field (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (fun x => η x • f (φ x)) :=
  h.smooth_mul fun x hx => hf.comp_contDiffAt x ((h.smoothAt hx).of_le (by simp))

theorem continuous_field (hf : Continuous f) :
    Continuous (fun x => η x • f (φ x)) :=
  contDiff_zero.mp (h.base.smooth_field (contDiff_zero.mpr hf))

theorem smooth_pull (hf : ContDiff ℝ m f) : ContDiff ℝ m (pullMask φ η f) :=
  contDiff_periodSum (h.compact_mul _) (h.smooth_field hf)

theorem continuous_pull (hf : Continuous f) : Continuous (pullMask φ η f) :=
  continuous_periodSum (h.compact_mul _) (h.continuous_field hf)

theorem hasSum (f : V n → E) (x) :
    HasSum (fun k => η (x + grid k) • f (φ (x + grid k))) (pullMask φ η f x) :=
  hasSum_period (h.compact_mul (fun y => f (φ y))) x

theorem map_pull (L : E →L[ℝ] F) (f : V n → E) :
    pullMask φ η (L ∘ f) = L ∘ pullMask φ η f :=
  funext fun x => (h.hasSum _ _).unique (by
    simpa only [Function.comp_def, map_smul] using L.hasSum (h.hasSum f x))

/-! ## Change of variables and adjoint -/

omit h in
private theorem det_jacmat (ψ : V n → V n) (y) :
    (jacmat ψ y).det = (fderiv ℝ ψ y).det :=
  LinearMap.det_toMatrix' _

private theorem restrict_mul (g : V n → E) :
    ∫ x in U, η x • g x = ∫ x, η x • g x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [show η x = 0 from not_ne_iff.mp (fun hn => hx (h.support hn)), zero_smul]

theorem cov (g : V n → V n → E) :
    ∫ x, η x • g x (φ x) = ∫ y, adjMask W ψ η y • g (ψ y) y := by
  have image : ψ '' W = U :=
    h.inv_map.image_subset.antisymm (fun x hx => ⟨φ x, h.map hx, h.left hx⟩)
  rw [← h.restrict_mul, ← h.dual.restrict_mul, ← image,
    integral_image_eq_integral_abs_det_fderiv_smul volume h.open_target.measurableSet
      (fun _ hy => (h.inv_diff hy).hasFDerivAt.hasFDerivWithinAt) h.dual.left.injOn]
  exact setIntegral_congr_fun h.open_target.measurableSet fun y hy => by
    rw [adjMask, Set.indicator_of_mem hy, det_jacmat, h.right hy, mul_smul]

theorem integral_pull (hf : Continuous f) :
    ∫ x, pullMask φ η f x ∂tvol = ∫ y, adjMask W ψ η y • f y := by
  rw [pullMask, integral_periodSum
    ((h.continuous_field hf).integrable_of_hasCompactSupport (h.compact_mul _))]
  exact h.cov (fun _ => f)

theorem unfold_pair (L : E →L[ℝ] F →L[ℝ] G) (hf : Continuous f) (hg : Continuous g) (pf : TPer f) :
    ∫ x, L (f x) (pullMask φ η g x) ∂tvol = ∫ x, η x • L (f x) (g (φ x)) := by
  have hc : Continuous (fun x => η x • L (f x) (g (φ x))) := by
    simp_rw [← map_smul]
    exact (L.continuous.comp hf).clm_apply (h.continuous_field hg)
  rw [← integral_periodSum (hc.integrable_of_hasCompactSupport (h.compact_mul _))]
  refine integral_congr_ae (Eventually.of_forall fun x => HasSum.unique ?_
    (hasSum_period (h.compact_mul _) x))
  simpa only [pf.add_grid, map_smul] using (L (f x)).hasSum (h.hasSum g x)

theorem adjoint (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Continuous f) (hg : Continuous g) (pf : TPer f) (pg : TPer g) :
    ∫ x, L (f x) (pullMask φ η g x) ∂tvol =
      ∫ y, L (pullMask ψ (adjMask W ψ η) f y) (g y) ∂tvol := by
  rw [h.unfold_pair L hf hg pf, h.cov (fun x y => L (f x) (g y))]
  exact (h.dual.unfold_pair L.flip hg hf pg).symm

theorem pull_coeff {g : V n → ℂ} (pg : TPer g) (hg : Continuous g) (k) :
    analyze (pullMask φ η g) k =
      pair (analyze (pullMask ψ (adjMask W ψ η) (osc k))) (analyze g) := by
  rw [← pair_unit_left (analyze _) k, ← analyze_osc,
    pair_analyze (memLp_tvol (continuous_osc _) _) (memLp_tvol (h.continuous_pull hg) _),
    pair_analyze (memLp_tvol (h.dual.continuous_pull (continuous_osc _)) _) (memLp_tvol hg _)]
  exact h.adjoint ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap)
    (continuous_osc k) hg (tper_osc k) pg

theorem kernel_adj (k l) :
    analyze (pullMask φ η (osc l)) k =
      conj (analyze (pullMask ψ (adjMask W ψ η) (osc k)) l) := by
  rw [h.pull_coeff (tper_osc _) (continuous_osc _), analyze_osc, pair_unit_right]

theorem mat_eq_adj :
    mat (pullMaskK φ η) = mat (adj (pullMaskK ψ (adjMask W ψ η))) := by
  funext k l
  rw [mat_adj, pullMaskK, pullMaskK, mat_scalarK, mat_scalarK]
  exact h.kernel_adj _ _

theorem pullMaskK_analyze {g : V n → ℂ} (pg : TPer g) (hg : Continuous g) :
    pullMaskK φ η (analyze g) = analyze (pullMask φ η g) := by
  funext k
  rw [h.pull_coeff pg hg]
  refine produces_scalarK _ _ _ _ ?_
  simp_rw [h.kernel_adj k]
  refine Fits.hasSum_pair ?_ (fits_analyze (memLp_tvol hg _))
  rw [inv_one]
  exact fits_analyze (memLp_tvol (h.dual.continuous_pull (continuous_osc _)) _)

theorem sends (pf : TPer f) (hf : Continuous f) :
    Physical.Sends (pullMaskK φ η) f (pullMask φ η f) := by
  refine ⟨tper_periodSum _, h.continuous_pull hf, fun L => ?_⟩
  let L' := Complex.ofRealCLM.comp L
  change analyze (L' ∘ pullMask φ η f) = pullMaskK φ η (analyze (L' ∘ f))
  rw [← h.map_pull]
  exact (h.pullMaskK_analyze (pf.map L') (L'.continuous.comp hf)).symm

/-! ## L² Schur test -/

theorem absMask : MaskChange 0 U W φ ψ (fun x => |η x|) where
  mask := contDiff_zero.mpr h.mask.continuous.abs
  compact := h.compact.norm
  sub := (closure_mono (show Function.support (fun x => |η x|) ⊆ Function.support η from
    fun _ hx => abs_ne_zero.mp hx)).trans h.sub
  __ := h.base

omit h in
theorem adj_abs :
    adjMask W ψ (fun x => |η x|) = fun y => |adjMask W ψ η y| := by
  funext y
  by_cases hy : y ∈ W <;> simp [adjMask, hy, abs_mul]

theorem pointwise_sq (f : V n → E) (x) :
    ‖pullMask φ η f x‖ ^ 2 ≤
      periodSum (fun y => |η y|) x * pullMask φ (fun y => |η y|) (fun y => ‖f y‖ ^ 2) x := by
  refine le_of_tendsto_of_tendsto' (Tendsto.pow (Tendsto.norm (h.hasSum f x)) 2)
    (Tendsto.mul (hasSum_period h.absMask.compact x) (h.absMask.hasSum _ x)) fun s => ?_
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => abs_nonneg _)
    (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun k _ => ?_
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq |η _|, mul_assoc, smul_eq_mul]

theorem integral_periodic (pf : TPer f) (hf : Continuous f) :
    ∫ x, pullMask φ η f x ∂tvol =
      ∫ y, periodSum (adjMask W ψ η) y • f y ∂tvol := by
  have a := h.adjoint (ContinuousLinearMap.lsmul ℝ ℝ)
    (continuous_const (y := (1 : ℝ))) hf (fun _ _ => rfl) pf
  simpa [pullMask] using a

variable {A B : ℝ}

omit h in
private theorem nonneg (hA : ∀ x, periodSum (fun y => |η y|) x ≤ A) : 0 ≤ A :=
  (tsum_nonneg (fun _ => abs_nonneg _)).trans (hA 0)

theorem l2 (hA : ∀ x, periodSum (fun y => |η y|) x ≤ A)
    (hB : ∀ y, periodSum (fun y => |adjMask W ψ η y|) y ≤ B)
    (pf : TPer f) (hf : Continuous f) :
    ∫ x, ‖pullMask φ η f x‖ ^ 2 ∂tvol ≤ A * B * ∫ y, ‖f y‖ ^ 2 ∂tvol := by
  have cf := hf.norm.pow 2
  calc
    _ ≤ ∫ x, A * pullMask φ (fun y => |η y|) (fun y => ‖f y‖ ^ 2) x ∂tvol := by
      apply integral_mono
      · exact integrable_tvol ((h.continuous_pull hf).norm.pow 2)
      · exact (integrable_tvol (h.absMask.continuous_pull cf)).const_mul _
      · exact fun x => (h.pointwise_sq f x).trans (mul_le_mul_of_nonneg_right (hA x)
          (tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))
    _ ≤ _ := by
      rw [integral_const_mul, h.absMask.integral_periodic (pf.map (fun x => ‖x‖ ^ 2)) cf, adj_abs,
        mul_assoc, ← integral_const_mul B]
      refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ ?_) (nonneg hA)
      · exact integrable_tvol ((continuous_periodSum h.dual.absMask.compact
          h.dual.absMask.mask.continuous).smul cf)
      · exact (integrable_tvol cf).const_mul _
      · exact fun y => mul_le_mul_of_nonneg_right (hB y) (sq_nonneg _)

theorem bd (hA : ∀ x, periodSum (fun y => |η y|) x ≤ A)
    (hB : ∀ y, periodSum (fun y => |adjMask W ψ η y|) y ≤ B) :
    Bd 1 1 (pullMaskK φ η) √(A*B) := by
  apply Bd.of_test byRows_pullMaskK
  intro x hx bx
  have hc := continuous_synth hx.summable
  have hp := tper_synth x
  have he : ∫ y, ‖synth x y‖ ^ 2 ∂tvol ≤ 1 := by
    simpa using ((ball_analyze_iff (memLp_tvol hc _)).mp
      (by rwa [analyze_synth hx.summable] : Ball 1 _ 1)).2
  have nn := mul_nonneg (nonneg hA) (nonneg hB)
  rw [← analyze_synth hx.summable, h.pullMaskK_analyze hp hc,
    ball_analyze_iff (memLp_tvol (h.continuous_pull hc) _), Real.sq_sqrt nn]
  exact ⟨Real.sqrt_nonneg _, (h.l2 hA hB hp hc).trans (mul_le_of_le_one_right nn he)⟩

theorem exists_bound : ∃ A, ∀ x, periodSum (fun y => |η y|) x ≤ A := by
  obtain ⟨A, hA⟩ := (tper_periodSum _).exists_bound
    (continuous_periodSum h.absMask.compact h.absMask.mask.continuous)
  exact ⟨A, fun x => (le_abs_self _).trans (hA x)⟩

theorem maps_one : Maps 1 1 (pullMaskK φ η) := by
  obtain ⟨_, hA⟩ := h.exists_bound
  obtain ⟨_, hB⟩ := h.dual.exists_bound
  exact (h.bd hA hB).maps

/-! ### Short masks -/

omit h in
theorem global (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hl : Function.LeftInverse ψ φ) (hr : Function.RightInverse ψ φ)
    (hc : Continuous η) (hs : ∀ ⦃x⦄, η x ≠ 0 → ‖x‖ ≤ 1 / 4) :
    MaskChange 0 Set.univ Set.univ φ ψ η :=
  ⟨isOpen_univ, isOpen_univ, Set.mapsTo_univ .., Set.mapsTo_univ .., fun _ _ => hl _, fun _ _ => hr _,
    by rw [zero_add]; exact hφ.contDiffOn, by rw [zero_add]; exact hψ.contDiffOn,
    contDiff_zero.mpr hc,
    .of_support_subset_isCompact (isCompact_closedBall 0 (1 / 4))
      (fun x hx => by simpa using hs hx), Set.subset_univ _⟩

omit h in
theorem adjMask_univ :
    adjMask Set.univ ψ η = fun y => |(jacmat ψ y).det| * η (ψ y) :=
  Set.indicator_univ _

omit h in
private theorem period_short (hs : ∀ ⦃x⦄, η x ≠ 0 → ‖x‖ ≤ 1 / 4)
    (hA : ∀ x, |η x| ≤ A) (x) :
    periodSum (fun y => |η y|) x ≤ A := by
  obtain ⟨k,hk⟩ := exists_norm_add_grid_le x
  rw [← tper_periodSum _ x k, periodSum_eq_of_small (r := 1 / 4)]
  · exact hA _
  · exact fun y hy => hs (abs_ne_zero.mp hy)
  · exact hk.trans_lt (by norm_num)

theorem bd_short
    (hs : ∀ ⦃x⦄, η x ≠ 0 → ‖x‖ ≤ 1 / 4)
    (ht : ∀ ⦃x⦄, η x ≠ 0 → ‖φ x‖ ≤ 1 / 4)
    (hA : ∀ x, |η x| ≤ A)
    (hB : ∀ x, |(jacmat ψ (φ x)).det| * |η x| ≤ B) :
    Bd 1 1 (pullMaskK φ η) √(A*B) := by
  refine h.bd (period_short hs hA) (period_short ?_ ?_)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := h.support_adj ▸ (show y ∈ Function.support (adjMask W ψ η) from hy)
    exact ht hx
  · intro y
    by_cases hy : y ∈ W
    · rw [adjMask, Set.indicator_of_mem hy, abs_mul, abs_abs]
      simpa only [h.right hy] using hB (ψ y)
    · rw [adjMask, Set.indicator_of_notMem hy, abs_zero]
      exact (mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hB 0)

/-! ## Differentiation -/

theorem pdMask {l : ℕ∞ω} (hl : l+1 ≤ m) (i) :
    MaskChange l U W φ ψ (pd i η) where
  mask := h.mask.pd i hl
  compact := compact_pd h.compact i
  sub := (tsupport_fderiv_apply_subset ℝ _).trans h.sub
  __ := h.of_le (le_trans (by simp) hl)

theorem chain (i j) : MaskChange m U W φ ψ (fun x => η x * pd i φ x j) where
  mask := h.smooth_mul (g := fun x => pd i φ x j)
    (fun _ hx => contDiffAt_pi.mp ((h.smoothAt hx).pd i le_rfl) j)
  compact := h.compact_mul (fun x => pd i φ x j)
  sub := (tsupport_smul_subset_left η (fun x => pd i φ x j)).trans h.sub
  __ := h

private theorem pd_field (hm : 1 ≤ m) (hf : ContDiff ℝ 1 f) (i x) :
    pd i (fun x => η x • f (φ x)) x =
      pd i η x • f (φ x) + ∑ j, (η x * pd i φ x j) • pd j f (φ x) := by
  by_cases hx : x ∈ tsupport η
  · have d := h.diff (h.sub hx)
    have df := hf.differentiable (by simp) (φ x)
    change pd i (fun y => η y • (f ∘ φ) y) x = _
    rw [pd_fun_smul (h.mask.differentiable (ne_of_gt (zero_lt_one.trans_le hm)) x) (df.comp x d),
      pd_comp df d, fderiv_apply_eq_sum_pd, Finset.smul_sum]
    simp only [mul_smul, Function.comp_apply]
  · have z := notMem_tsupport_iff_eventuallyEq.mp hx
    have Z : (fun x => η x • f (φ x)) =ᶠ[𝓝 x] 0 := z.mono fun y hy => by simp [hy]
    rw [Z.pd_eq, z.pd_eq, z.eq_of_nhds]
    simp [pd_zero]

theorem pd_pull (hm : 1 ≤ m) (hf : ContDiff ℝ 1 f) (i) :
    pd i (pullMask φ η f) = pullMask φ (pd i η) f +
      ∑ j, pullMask φ (fun x => η x * pd i φ x j) (pd j f) := by
  rw [pullMask, pd_periodSum (h.compact_mul _)
    (((h.of_le hm).smooth_field hf).differentiable (by simp))]
  funext x
  rw [Pi.add_apply, Finset.sum_apply, periodSum]
  have hpd := h.pdMask (l := 0) (by simpa) i
  exact (((hpd.hasSum _ _).add (hasSum_sum fun _ _ => (h.chain _ _).hasSum _ _)).congr_fun
    (fun _ => h.pd_field hm hf i _)).tsum_eq

omit h in
private theorem pull_pd_osc (j) (l : Λ n) :
    pullMask φ η (pd j (osc l)) = (Complex.I * freq l j) • pullMask φ η (osc l) := by
  funext x
  rw [Pi.smul_apply, smul_eq_mul, pullMask, pullMask, periodSum, periodSum, ← tsum_mul_left]
  exact tsum_congr fun _ => by rw [pd_osc, mul_smul_comm]

/-- Exact operator chain rule (also outside spaces of boundedness). -/
theorem diff_pull (hm : 1 ≤ m) (i) :
    diffOp i ∘ₗ pullMaskK φ η =
      pullMaskK φ (pd i η) +
        ∑ j, pullMaskK φ (fun x => η x * pd i φ x j) ∘ₗ diffOp j := by
  simp only [diffOp, pullMaskK, diagOp_comp_scalarK, scalarK_comp_diagOp, ← map_sum, ← map_add]
  refine congrArg scalarK (funext fun k => funext fun l => ?_)
  have hp : TPer (pullMask φ η (osc l)) := tper_periodSum _
  rw [← diffOp_apply,
    ← analyze_pd hp ((h.of_le hm).smooth_pull (contDiff_osc l)), h.pd_pull hm]
  · simp only [map_add, map_sum, pull_pd_osc, map_smul, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  · exact contDiff_osc _

/-! ## Sobolev bounds -/

omit h in
private theorem maps_lift {w z : Wt (Λ n)} {T : Op (Λ n) (Λ n)} (hT : Maps w z T)
    (hd : ∀ i, Maps w z (diffOp i ∘ₗ T)) :
    Maps w (z * sob 1) T := by
  obtain ⟨a, ha⟩ := hT
  choose b hb using hd
  refine ⟨√(a ^ 2 + ∑ i, b i ^ 2), Real.sqrt_nonneg _, fun hx =>
    .of_diffOp (ha.ap hx) (fun i => (hb i).ap hx) (mul_nonneg (Real.sqrt_nonneg _) hx.nonneg) ?_⟩
  simp_rw [mul_pow, ← Finset.sum_mul, ← add_mul]
  rw [Real.sq_sqrt (by positivity)]

theorem maps_nat {k : ℕ} (hk : k ≤ m) :
    Maps (sob k) (sob k) (pullMaskK φ η) := by
  induction k generalizing m η with
  | zero => simpa using h.maps_one
  | succ k ih =>
    rw [Nat.cast_succ] at hk ⊢
    rw [sob_add]
    have hk' : (k : ℕ∞ω) ≤ m := le_trans (by simp) hk
    have hw : sob (n := n) k ≤ sob k * sob 1 := by
      rw [← sob_add]; exact sob_mono (by simp)
    refine maps_lift ((ih h hk').wmono hw le_rfl) fun i => ?_
    rw [h.diff_pull (le_trans (by simp) hk)]
    exact ((ih (h.pdMask hk i) le_rfl).wmono hw le_rfl).add
      (.sum fun j _ => (ih (h.chain i j) hk').comp (bd_diffOp _ _).maps)

theorem maps_neg_nat {k : ℕ} (hk : k ≤ m) :
    Maps (sob (-k)) (sob (-k)) (pullMaskK φ η) := by
  rw [sob_neg]
  exact (((h.dual.maps_nat hk).adj.self.test.congr (fun _ _ => by rw [h.mat_eq_adj])).bd
    byRows_pullMaskK).maps

theorem maps_of_le {s : ℝ} {k : ℕ} (hk : k ≤ m) (hs : |s| ≤ k) :
    Maps (sob s) (sob s) (pullMaskK φ η) := by
  obtain ⟨a, ha⟩ := h.maps_neg_nat hk
  obtain ⟨b, hb⟩ := h.maps_nat hk
  exact ((ha.mono (le_max_left a b)).sob_interval (hb.mono (le_max_right _ _))
    (Set.Icc_subset_uIcc (abs_le.mp hs))).maps

end MaskChange

namespace MaskChange

variable (h : MaskChange ∞ U W φ ψ η)
include h

theorem maps (s : ℝ) : Maps (sob s) (sob s) (pullMaskK φ η) :=
  h.maps_of_le (WithTop.coe_le_coe.mpr le_top) (Nat.le_ceil _)

/-- Pullback under fixed localized diffeomorphism is bounded at every Sobolev order. -/
theorem torBall (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {f : V n → E} {r}, TorBall (sob s) f r →
      TorBall (sob s) (pullMask φ η f) (C*r) := by
  obtain ⟨C,hC⟩ := h.maps s
  exact ⟨C, hC.nonneg, fun hf => (h.sends hf.per hf.continuous).torBall hf hC⟩

end MaskChange

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
