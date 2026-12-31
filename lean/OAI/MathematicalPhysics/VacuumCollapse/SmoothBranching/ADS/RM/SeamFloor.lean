module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.RoughImpl.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughSylvester
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsDyadLP

/-!
# Sign and crossing estimates

Proof of the wall-power and crossing rules for the paired calculus.
We first justify commutation of the sign with wall-tangent momenta,
and related formulas, by smoothing the sign. Then we prove the
crossing estimate via a Sylvester argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SeamFloor

set_option autoImplicit false

noncomputable section

section

open MeasureTheory Filter Micro Ultra SeamCore
open scoped Topology ComplexConjugate ContDiff

variable {I J : Type}

/-! ## Powers as multipliers -/

theorem abs_z (p : ESU) : |ESU.z p| ≤ 1 := sph.abs_le_one p.2 3

theorem cont_z : Continuous ESU.z := (ESU.cm_z (k := 0)).continuous

section

theorem cont_zc : Continuous (fun p => (ESU.z p : ℂ)) := Complex.continuous_ofReal.comp cont_z

variable (s : Bool) (k : ℕ)

theorem meas_side : MeasurableSet {p | onSide s p} := by
  cases s
  · exact measurableSet_lt cont_z.measurable measurable_const
  · exact measurableSet_le measurable_const cont_z.measurable

theorem not_side (p : ESU) : onSide (!s) p ↔ ¬ onSide s p := by
  cases s <;> simp [onSide]

theorem meas_pow : Measurable (sidePowerFn s k) :=
  .ite (meas_side s) (cont_z.measurable.complex_ofReal.pow_const _) measurable_const

theorem norm_pow_le (p) : ‖sidePowerFn s k p‖ ≤ 1 := by
  unfold sidePowerFn
  split
  · simpa using pow_le_one₀ (abs_nonneg _) (abs_z p) (n := k)
  · simp

variable [Period]

theorem mem_pow {q} : MemLp (sidePowerFn s k) q cylVol :=
  .of_bound (meas_pow s k).aestronglyMeasurable 1 (.of_forall (norm_pow_le s k))

theorem dag_pow : (sidePower (I := I) s k)† = sidePower s k := by
  rw [sidePower_eq, dag_scalarOp]
  congr 1
  funext p
  by_cases h : onSide s p <;> simp [sidePowerFn, h]

variable [BaseAPI]

theorem mem_z (n : ℕ) : MemLp (fun p => (ESU.z p : ℂ) ^ n) 2 cylVol :=
  memLp_cylVol (cont_zc.pow n)

variable [Fintype I]

theorem wall_pow : (wallOp (I := I)) ^ k = scalarOp (fun p => (ESU.z p : ℂ) ^ k) := by
  induction k with
  | zero =>
    simp only [MatOp.pow_zero, pow_zero]
    exact scalarOp_one.symm
  | succ k ih =>
    rw [MatOp.pow_succ, ih, wallOp, scalarOp_mul_scalarOp
      (memLp_cylVol cont_zc) (mem_z k)]
    simp only [pow_succ']

theorem side_sum : sidePower true k + sidePower false k = (wallOp (I := I)) ^ k := by
  rw [wall_pow, sidePower_eq, sidePower_eq, ← map_add]
  congr 1
  funext p
  by_cases h : 0 ≤ ESU.z p
  · simp [sidePowerFn, onSide, h, not_lt.mpr h]
  · simp [sidePowerFn, onSide, h, not_le.mp h]

theorem side_fiber :
    sidePower (I := I) s k =
      fiberOp (fun _ => sscalarOp (fun q => sidePowerFn s k (0, q))) := by
  have hm : MemLp (fun q => sidePowerFn s k (0, q)) 1 area3 :=
    .of_bound ((meas_pow s k).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      1 (.of_forall fun _ => norm_pow_le s k _)
  rw [← scalarOp_space (memLp_one_iff_integrable.mp hm), sidePower_eq]
  rfl

theorem side_mb : MBd 1 1 (sidePower (I := I) s k) 1 := by
  rw [sidePower_eq]
  exact mbd_scalarOp (meas_pow s k).aestronglyMeasurable (.of_forall (norm_pow_le s k))

end

theorem makePowers [BaseAPI] : Powers where
  measurableSet_onSide := meas_side
  measurable_sidePowerFn := meas_pow
  per_sidePowerFn _ _ _ := rfl
  norm_sidePowerFn_le := norm_pow_le
  memLp_sidePowerFn s k := mem_pow s k
  dag_wallOp {_ _ _} := by rw [wallOp, dag_scalarOp]; simp
  wallOp_pow k := wall_pow k
  dag_sidePower s k := dag_pow s k
  sidePower_sum k := side_sum k
  sidePower_sum_zero {_ _ _} := by rw [side_sum, MatOp.pow_zero]
  sidePower_mul s k l := by
    simp only [sidePower_eq]
    rw [scalarOp_mul_scalarOp (mem_pow _ _) (mem_pow _ _)]
    congr 1
    funext p
    by_cases h : onSide s p <;> simp [sidePowerFn, h, pow_add]
  sidePower_mul_not s k l := by
    rw [sidePower_eq, sidePower_eq, scalarOp_mul_scalarOp (mem_pow _ _) (mem_pow _ _)]
    refine (congrArg _ ?_).trans (map_zero _)
    funext p
    by_cases h : onSide s p <;> simp [sidePowerFn, not_side, h]
  wallOp_pow_sidePower s k l := by
    simp only [wall_pow, sidePower_eq]
    rw [scalarOp_mul_scalarOp (mem_z _) (mem_pow _ _)]
    congr 1
    funext p
    by_cases h : onSide s p <;> simp [sidePowerFn, h, pow_add]
  sidePower_wallOp_pow s k l := by
    simp only [wall_pow, sidePower_eq]
    rw [scalarOp_mul_scalarOp (mem_pow _ _) (mem_z _)]
    congr 1
    funext p
    by_cases h : onSide s p <;> simp [sidePowerFn, h, pow_add]
  sidePower_coeff s k _ hf := by rw [sidePower_eq, scalarOp_coeff (mem_pow s k) hf]
  sidePower_comm_scalar s k _ hf := by
    rw [sidePower_eq, scalarOp_mul_scalarOp (mem_pow s k) hf,
      scalarOp_mul_scalarOp hf (mem_pow s k)]
    simp only [mul_comm]
  sidePower_comm_matrix s k _ hf := by
    rw [sidePower_eq, sidePower_eq, scalarOp_mul_matrixOp (mem_pow s k) hf,
      matrixOp_mul_scalarOp hf (mem_pow s k)]
  mbd_sidePower s k := side_mb s k
  mbd_sidePower_temp {_ I _} s k r := by
    have h : MBd (temp 0) (temp 0) (sidePower (I := I) s k) 1 := by
      rw [SobWt.zero]; exact side_mb _ _
    rw [side_fiber, mbd_temp_fiberOp_iff] at h ⊢
    simpa using h
  sidePower_same_time _ _ _ _ h := by
    rw [side_fiber, fiberOp_get] at h
    split at h
    · assumption
    · contradiction

/-! ## Smoothing the wall powers

Use a transition at scale `1/n`. The derivative on this cutoff
comes with a factor `z`, either directly from the wall power, or
from a tangential derivative of `z` by smooth (here just continuous)
division. This gives a continuous majorant uniformly in `n`, while
there is pointwise convergence (of the multiplier and desired
commutator) even on the wall. Thus the matrices converge entrywise
by dominated convergence. And we can multiply through the limit:
multipliers are bounded on L², and although we are composing with
momenta which lose a derivative, the estimates `H¹ → L²` and
`L² → H⁻¹` are enough.
-/

section

variable (s : Bool) (k : ℕ)

def cut (s : Bool) (x : ℝ) :=
  if s then 1 - Real.smoothTransition (-x) else Real.smoothTransition (-x)

theorem cd_cut : ContDiff ℝ 1 (cut s) := by
  have h : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  cases s
  · exact h.comp contDiff_id.neg
  · exact contDiff_const.sub (h.comp contDiff_id.neg)

theorem abs_cut (x) : |cut s x| ≤ 1 := by
  have hl := Real.smoothTransition.nonneg (-x)
  have hu := Real.smoothTransition.le_one (-x)
  unfold cut
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem cut_pos {x} (h : 0 ≤ x) : cut s x = if s then 1 else 0 := by
  simp [cut, Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr h)]

theorem cut_neg {x} (h : x ≤ -1) : cut s x = if s then 0 else 1 := by
  simp [cut, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -x)]

def layer (s : Bool) (x : ℝ) := x * deriv (cut s) x

theorem layer_zero {x : ℝ} (h : 0 ≤ x ∨ x < -1) : layer s x = 0 := by
  rcases h with h | h
  · rcases h.eq_or_lt with h | h
    · simp [layer, ← h]
    have he : cut s =ᶠ[𝓝 x] fun _ => if s then 1 else 0 :=
      (eventually_ge_nhds h).mono fun _ => cut_pos s
    simp [layer, he.deriv_eq]
  · have he : cut s =ᶠ[𝓝 x] fun _ => if s then 0 else 1 :=
      (eventually_le_nhds h).mono fun _ => cut_neg s
    simp [layer, he.deriv_eq]

theorem layer_bound : ∃ C, ∀ x, |layer s x| ≤ C := by
  have hc : Continuous (layer s) := continuous_id.mul ((cd_cut s).continuous_deriv le_rfl)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases h : 0 ≤ x ∨ x < -1
  · rw [layer_zero _ h, abs_zero]; exact le_max_right ..
  · push Not at h
    exact (hC x ⟨h.2, h.1.le⟩).trans (le_max_left ..)

def approxFn (s : Bool) (k n : ℕ) (p : ESU) : ℂ :=
  ((cut s (n * ESU.z p) * ESU.z p ^ k : ℝ) : ℂ)

theorem norm_approx (n : ℕ) (p : ESU) : ‖approxFn s k n p‖ ≤ 1 := by
  rw [approxFn, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow]
  exact (mul_le_of_le_one_left (by positivity) (abs_cut _ _)).trans (pow_le_one₀ (abs_nonneg _) (abs_z _))

theorem cm_approx (n : ℕ) : Cm ESU 1 (approxFn s k n) :=
  ESU.cm_z.postcomp (Complex.ofRealCLM.contDiff.comp
    (((cd_cut s).comp (contDiff_const.mul contDiff_id)).mul (contDiff_id.pow k)))

theorem eventually_eq (p : ESU) : ∀ᶠ n in atTop,
    approxFn s k n p = sidePowerFn s k p ∧ layer s (n * ESU.z p) = 0 := by
  by_cases h : 0 ≤ ESU.z p
  · filter_upwards with n
    have h' := mul_nonneg (Nat.cast_nonneg n) h
    refine ⟨?_, layer_zero s (.inl h')⟩
    cases s <;> simp [approxFn, sidePowerFn, onSide, h, not_lt.mpr h, cut_pos _ h']
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (-1 / ESU.z p))] with n hn
    have hn : (n : ℝ) * ESU.z p < -1 := (div_lt_iff_of_neg (not_le.mp h)).mp hn
    refine ⟨?_, layer_zero s (.inr hn)⟩
    cases s <;> simp [approxFn, sidePowerFn, onSide, h, not_le.mp h, cut_neg _ hn.le]

variable (v : ESU → V 4)

theorem vf_z {g : ℝ → ℂ} (p : ESU) {a} (h : HasDerivAt g a (ESU.z p)) :
    vfDer v (fun p => g (ESU.z p)) p = vfDer v ESU.z p • a := by
  rw [vfDer, vfDer, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Ederiv, frD_postcomp _ (ESU.cm_z p) h.differentiableAt, h.hasFDerivAt.fderiv, smul_assoc]
  rfl

theorem der_approx {η : ESU → ℝ}
    (h : ∀ p, vfDer v ESU.z p * ESU.z p ^ k = η p * ESU.z p) (n : ℕ) (p) :
    vfDer v (approxFn s k n) p =
      k * Complex.ofReal (vfDer v ESU.z p) * approxFn s (k - 1) n p +
        (η p : ℂ) * (layer s (n * ESU.z p) : ℂ) := by
  have hd := ((cd_cut s).differentiable (by simp) (n * ESU.z p)).hasDerivAt
  have he := ((hd.comp _ ((hasDerivAt_id' (ESU.z p)).const_mul (n : ℝ))).mul
    (hasDerivAt_pow k (ESU.z p))).ofReal_comp
  refine (vf_z v p he).trans ?_
  rw [Complex.real_smul]
  simp only [approxFn, layer, Function.comp_apply]
  norm_cast
  linear_combination (norm := ring_nf!) (deriv (cut s) (n * ESU.z p) * n) * h p

end

section

variable [BaseAPI] [Period]

theorem continuous_int {E : Type} [NormedAddCommGroup E] {f : ESU → E}
    (h : Continuous f) : Integrable f cylVol :=
  memLp_one_iff_integrable.mp (memLp_cylVol h)

theorem scalar_limit {f : ℕ → ESU → ℂ} {g : ESU → ℂ} {d : ESU → ℝ}
    (hf : ∀ n, Continuous (f n)) (hg : Integrable g cylVol) (hd : Continuous d)
    (hb : ∀ n p, ‖f n p‖ ≤ d p) (he : ∀ p, ∀ᶠ n in atTop, f n p = g p) :
    Tendsto (fun n => scalarOp (I := I) (f n)) atTop (𝓝 (scalarOp g)) := by
  apply MatOp.tendsto_iff.mpr
  intro j i
  simp only [scalarOp_get (continuous_int (hf _)), scalarOp_get hg]
  apply Tendsto.mul_const
  have cj := (cm_cmode j.1).continuous.star
  have ci := (cm_cmode i.1).continuous
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (cj.mul ((hf n).mul ci)).aestronglyMeasurable)
    (continuous_int (cj.norm.mul (hd.mul ci.norm))) ?_ ?_
  · intro n
    filter_upwards with p
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hb n p) (norm_nonneg _)) (norm_nonneg _)
  · filter_upwards with p
    exact tendsto_const_nhds.congr' ((he p).mono (by intro n hn; rw [← hn]))

theorem limit_approx (s : Bool) (k : ℕ) :
    Tendsto (fun n => scalarOp (I := I) (approxFn s k n)) atTop (𝓝 (sidePower s k)) := by
  rw [sidePower_eq]
  exact scalar_limit (fun _ => (cm_approx s k _).continuous)
    (memLp_one_iff_integrable.mp (mem_pow s k)) continuous_const (norm_approx s k)
    (fun p => (eventually_eq s k p).mono fun _ h => h.1)

theorem limit_layer (s : Bool) {η : ESU → ℝ} (h : Continuous η) :
    Tendsto (fun n : ℕ => scalarOp (I := I)
      (fun p => (η p : ℂ) * (layer s (n * ESU.z p) : ℂ))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := layer_bound s
  have hc : Continuous (layer s) := continuous_id.mul ((cd_cut s).continuous_deriv le_rfl)
  rw [← map_zero scalarOp]
  refine scalar_limit (fun _ => (Complex.continuous_ofReal.comp h).mul
    (Complex.continuous_ofReal.comp (hc.comp (continuous_const.mul cont_z)))) (integrable_zero _ _ _)
    (h.norm.mul (continuous_const (y := C))) ?_ ?_
  · intro n p
    rw [norm_mul, Complex.norm_real, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · intro p
    filter_upwards [eventually_eq s 0 p] with _ he
    simp [he.2]

variable [Fintype I]

theorem mbd_approx (s : Bool) (k n : ℕ) :
    MBd 1 1 (scalarOp (I := I) (approxFn s k n)) 1 :=
  mbd_scalarOp (cm_approx s k n).continuous.aestronglyMeasurable (.of_forall (norm_approx s k n))

variable [RoughAPI] {v : ESU → V 4}

theorem mom_h1 (hp : Per v) (hv : Cm ESU 1 v) : MMaps (full 1) 1 (momOp (I := I) v) := by
  rw [momOp_eq hp hv, diffOp_def]
  apply MMaps.smul
  apply MMaps.add
  · refine MMaps.sum fun i _ => .mul (mmaps_scalarOp (memLp_cylVol
      (Complex.continuous_ofReal.comp (hv.apply i).continuous))) ?_
    simpa using (mbd_frameOp (I := I) i 0).maps
  · exact (mmaps_scalarOp (memLp_cylVol
      ((Complex.continuous_ofReal.comp (RoughImpl.Momentum.div_cont hv)).div_const _))).wmono
        (full.one_le zero_le_one) le_rfl

theorem comm (hp : Per v) (hv : Cm ESU 1 v) (s : Bool) (k : ℕ)
    {η : ESU → ℝ} (hc : Continuous η)
    (he : ∀ p, vfDer v ESU.z p * ESU.z p ^ k = η p * ESU.z p) :
    momOp (I := I) v ⊚ sidePower s k - sidePower s k ⊚ momOp v =
      (-Complex.I) • (scalarOp (fun p => (k : ℂ) * vfDer v ESU.z p) ⊚ sidePower s (k-1)) := by
  have hm := mom_h1 (I := I) hp hv
  have hm' := hm.dag
  rw [inv_one, dag_momOp] at hm'
  have hl := limit_approx (I := I) s k
  have hb := Eventually.of_forall (f := atTop) (mbd_approx (I := I) s k)
  refine tendsto_nhds_unique ((MatOp.tendsto_const_mul hm' hl hb).sub
    (MatOp.tendsto_mul_const hl hb hm)) ?_
  have hd : Continuous (fun p => (k : ℂ) * vfDer v ESU.z p) := continuous_const.mul
    (Complex.continuous_ofReal.comp (RoughImpl.der_cm hv ESU.cm_z).continuous)
  have hlim := (MatOp.tendsto_const_mul (mmaps_scalarOp (memLp_cylVol hd))
    (limit_approx (I := I) s (k-1)) (.of_forall (mbd_approx s (k-1)))).add (limit_layer s hc)
  rw [add_zero] at hlim
  refine (hlim.const_smul (-Complex.I)).congr ?_
  intro n
  dsimp only
  rw [momOp_comm_scalarOp hp hv (fun _ => rfl) (cm_approx s k n),
    scalarOp_mul_scalarOp (memLp_cylVol hd) (memLp_cylVol (cm_approx s (k-1) n).continuous),
    ← map_add]
  congr 2
  funext p
  exact (der_approx s k v he n p).symm

theorem comm_sign [LocalGeoAPI] (hp : Per v) (hv : Cm ESU 1 v) (ht : IsTangent v) (s : Bool) :
    momOp (I := I) v ⊚ sidePower s 0 = sidePower s 0 ⊚ momOp v := by
  have h := RoughImpl.Division.continuous_wallDiv (RoughImpl.der_cm hv ESU.cm_z)
    (fun _ => ht.wall)
  apply sub_eq_zero.mp
  rw [comm hp hv s 0 h (by
    intro p
    rw [pow_zero, mul_one, mul_comm]
    exact (smul_wallDiv ht.wall).symm)]
  simp only [Nat.cast_zero, zero_mul]
  rw [scalarOp_const, zero_smul, MatOp.zero_mul, smul_zero]

theorem comm_pos (hp : Per v) (hv : Cm ESU 1 v) (s : Bool) (k : ℕ) :
    momOp (I := I) v ⊚ sidePower s (k+1) - sidePower s (k+1) ⊚ momOp v =
      scalarOp (fun q => -Complex.I * (k+1 : ℂ) * vfDer v ESU.z q) ⊚ sidePower s k := by
  rw [comm hp hv s (k+1)
    ((RoughImpl.der_cm hv ESU.cm_z).continuous.mul (cont_z.pow k))
    (fun p => by simp [pow_succ, mul_assoc]),
    Nat.add_sub_cancel, ← MatOp.smul_mul, ← map_smul]
  simp only [Nat.cast_add, Nat.cast_one, mul_assoc]
  rfl

theorem comm_frame (i : Fin 4) (s : Bool) (k : ℕ) :
    frameOp (I := I) i ⊚ sidePower s (k+1) - sidePower s (k+1) ⊚ frameOp i =
      scalarOp (fun q => (k+1 : ℂ) * Ederiv i ESU.z q) ⊚ sidePower s k := by
  have hp : Per (frameV i) := fun _ => rfl
  apply smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero)
  dsimp only
  rw [smul_sub, ← MatOp.smul_mul, ← MatOp.mul_smul, ← momOp_frameV,
    comm_pos hp cm_const, ← MatOp.smul_mul, ← map_smul]
  congr 2
  funext p
  simp [vfDer, frameV, mul_assoc]

end

theorem abs_ez (i : Fin 4) (p) : |Ederiv i ESU.z p| ≤ 1 := by
  rw [Ederiv_z]
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [vecT_succ, Pi.neg_apply, abs_neg]
    exact sph.abs_le_one p.2 i.castSucc

theorem h1 [BaseAPI] [RoughAPI] [Powers] [Fintype I] (s : Bool) (k : ℕ) :
    ∃ C : ℝ, ∀ [Period], MBd (full 1) (full 1) (sidePower (I := I) s (k+1)) C := by
  refine ⟨(1 + 2 * √(Fintype.card (Fin 4))) * (k+1), ?_⟩
  intro _
  have he := energy_full (I := I) 0
  rw [zero_add, SobWt.zero] at he
  refine mbd_energy_step he he ((mbd_sidePower s _).mono (by simp)) ?_
  intro i
  rw [comm_frame]
  have h : MBd 1 1 (scalarOp (I := I)
      (fun q => (k+1 : ℂ) * Ederiv i ESU.z q)) (k+1) := by
    apply mbd_scalarOp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((ESU.cm_z.Ederiv i).continuous))).aestronglyMeasurable
    filter_upwards with p
    have : ‖(k+1 : ℂ)‖ = (k+1 : ℝ) := by simpa using Complex.norm_natCast (k+1)
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [norm_mul, this, Complex.norm_real]
    exact mul_le_of_le_one_right (by positivity) (abs_ez i p)
  simpa only [mul_one] using (h.mul (mbd_sidePower s k)).wmono (full.one_le zero_le_one) le_rfl

/-! ## Rough estimates for sign and wall powers -/

variable [Fintype I] [Fintype J]
variable {b : Budget} {A : Hy ℝ} {m : ℝ} {X : Hy (COp I J)}

section

variable [BaseAPI] [LocalGeoAPI] [RoughAPI] [Powers] [HPeriod]
variable {p : Probe}

theorem ad_sign (hp : p.Valid true b) (s : Bool) :
    Ev (p.ad (sidePower (I := I) s 0) = 0) := by
  cases p with
  | scalar f =>
    filter_upwards [Coeff.memLp hp (p := 2)] with _ hf
    exact sub_eq_zero.mpr (sidePower_comm_scalar s 0 hf).symm
  | clock d =>
    filter_upwards [(coeff_clockFn (b := b) d).memLp (p := 2)] with _ hf
    exact sub_eq_zero.mpr (sidePower_comm_scalar s 0 hf).symm
  | vector v =>
    have hv : Coeff b 1 v := hp.1
    filter_upwards [hv.per, hv.cm 1, hp.2 rfl] with _ hv hc ht
    exact sub_eq_zero.mpr (comm_sign hv hc ht s)

theorem rough_sign (s : Bool) : Rough b 1 0 .T .T (sidePower (I := I) s 0) where
  test _ l hl := by
    cases l using List.reverseRecOn with
    | nil =>
      simp only [gainWord_nil, adWord_nil, sub_zero]
      exact ⟨fun _ => by
        simp only [add_zero]
        exact RMB.of_mbd (.of_forall (mbd_sidePower_temp s 0 _))⟩
    | append_singleton l p =>
      apply Shift.zero.congr
      filter_upwards [ad_sign (I := I) (hl p (by simp)) s] with _ he
      simp [adWord_append, he]

theorem rough_side (s : Bool) (k : ℕ) : Rough b 1 0 .T .T (sidePower (I := I) s k) := by
  have hw : Rough b 1 0 .T .T (wallOp (I := I)) := Rough.wallOp
  have h := (hw.pow k).mul (rough_sign s)
  simpa only [one_pow, one_mul, mul_zero, add_zero, wallOp_pow_sidePower] using h

theorem ad_side (hp : p.Valid true b) (k : ℕ) :
    ∃ f : Hy (ESU → ℂ), Coeff b 1 f ∧ (0 < p.gain → Ev (f = 0)) ∧
      ∀ s, Ev (p.ad (sidePower (I := I) s k) = scalarOp f ⊚ sidePower s k) := by
  cases k with
  | zero =>
    exact ⟨0, Coeff.zero, fun _ => .of_forall rfl, fun s => by simpa using ad_sign (I := I) hp s⟩
  | succ k =>
    cases p with
    | scalar f =>
      refine ⟨0, Coeff.zero, fun _ => .of_forall rfl, fun s => ?_⟩
      filter_upwards [Coeff.memLp hp (p := 2)] with _ hf
      rw [map_zero, MatOp.zero_mul]
      exact sub_eq_zero.mpr (sidePower_comm_scalar s _ hf).symm
    | clock d =>
      refine ⟨0, Coeff.zero, fun _ => .of_forall rfl, fun s => ?_⟩
      filter_upwards [(coeff_clockFn (b := b) d).memLp (p := 2)] with _ hf
      rw [map_zero, MatOp.zero_mul]
      exact sub_eq_zero.mpr (sidePower_comm_scalar s _ hf).symm
    | vector v =>
      have hv : Coeff b 1 v := hp.1
      let g : Hy (ESU → ℂ) := fun q => -Complex.I * (k+1 : ℂ) * vfDer v ESU.z q
      have hg : Coeff b 1 g := by
        unfold g
        simpa only [one_mul] using
          (Coeff.const_std (-Complex.I * (k+1 : ℂ))).mul (hv.der coeff_z).ofReal
      have hz : Ev (∀ q, ESU.z q = 0 → g q = 0) := by
        filter_upwards [hp.2 rfl] with _ ht q hq
        simp [g, ht.wall hq]
      have hd := hg.divideWall hz
      refine ⟨_, hd, by simp, fun s => ?_⟩
      filter_upwards [hv.per, hv.cm 1, hz, hg.memLp (p := 2), hd.memLp (p := 2)]
        with _ hp hv hz hg hd
      refine (comm_pos hp hv s k).trans ?_
      rw [sidePower_eq, sidePower_eq, scalarOp_mul_scalarOp hg (memLp_sidePowerFn _ _),
        scalarOp_mul_scalarOp hd (memLp_sidePowerFn _ _)]
      congr 1
      funext q
      unfold sidePowerFn
      split
      · have he := smul_wallDiv (hz q)
        rw [Complex.real_smul, mul_comm] at he
        rw [pow_succ', ← mul_assoc (wallDiv g q), he]
      · simp

theorem ad_z (hp : p.Valid true b) :
    ∃ f : Hy (ESU → ℂ), Coeff b 1 f ∧ (0 < p.gain → Ev (f = 0)) ∧
      Ev (p.ad wallOp = scalarOp f ⊚ wallOp (I := I)) := by
  obtain ⟨f, hf, hg, he⟩ := ad_side (I := I) hp 1
  refine ⟨_, hf, hg, ?_⟩
  filter_upwards [he true, he false] with _ ht hf
  have h := sidePower_sum (I := I) 1
  rw [MatOp.pow_one] at h
  rw [← h, Probe.ad_add, ht, hf, MatOp.mul_add]

end

theorem makeCommute [BaseAPI] [LocalGeoAPI] [RoughAPI] [Powers] : SeamCore.Commute where
  momOp_sidePower_zero := comm_sign
  comm_momOp_sidePower := comm_pos
  comm_frameOp_sidePower := comm_frame
  mbd_sidePower_succ_one := h1
  omb_sidePower_succ_one {_ I _ _} s k := by
    obtain ⟨C, h⟩ := h1 (I := I) s k
    exact (RMB.of_mbd (.of_forall h)).trans (.const _)
  rough_sidePower := rough_side
  ad_sidePower_zero := ad_sign
  ad_wallOp := ad_z
  ad_sidePower {_ I _ _ _} hp s k := by
    obtain ⟨f, hf, hg, he⟩ := ad_side (I := I) hp k
    exact ⟨f, hf, hg, he s⟩

/-! ## The wall-crossing argument

We want a sharp order gain for the operator

`(1₊ z) X (1₋)`

where `X` is rough and signs denote side restrictions. Heuristically `X`
pairs points at spatial distance of order `1/p`, for temporal frequency of
size `p`; when pairing across the wall this implies `|z|` also of order
`1/p` (or smaller).

On such a dyadic piece let `Y = (1₊) X (1₋)`. Then `L Y := |z| Y + Y |z|`
is the same as `[z,Y]`, so `L` gains an order (`1/p`); applying `L` twice
gains two orders. We will use the bound (norms of operators on L²):

`‖(1 + p |z|) Y‖ ≤ ‖(1 + p L)^2 Y‖`.

This is our Sylvester lemma. Now multiply
out to see `p |z| Y` is bounded at the same cost as `Y`, as desired. We can
repeat with temporal weights inserted both sides, hence sum the dyadic pieces
to gain one order in the sense of `Shift`, with no loss. Finally the form is
stable under the commutators in the definition of `Rough`.
-/

def distOp [Period] : COp I I := sidePower true 1 - sidePower false 1

def L [Period] (Y : COp I J) := distOp ⊚ Y + Y ⊚ distOp

section

variable [Period] [BaseAPI]

omit [Fintype I] [BaseAPI] in
theorem dist_mul (p : ℝ) : p • distOp (I := I) =
    scalarOp (fun q => (p * |ESU.z q| : ℝ)) := by
  rw [distOp, sidePower_eq, sidePower_eq, ← map_sub, ← LinearMap.map_smul_of_tower]
  congr 1
  funext q
  by_cases h : 0 ≤ ESU.z q
  · simp [sidePowerFn, onSide, h, not_lt.mpr h, abs_of_nonneg h, Complex.real_smul]
  · simp [sidePowerFn, onSide, h, not_le.mp h, abs_of_neg (not_le.mp h), Complex.real_smul]

theorem dist_sq {p : ℝ} (hp : 0 ≤ p) :
    ∃ C : COp I I, MMaps 1 1 C ∧ p • distOp = C† ⊚ C := by
  let f : ESU → ℂ := fun q => √(p * |ESU.z q|)
  have hm {r} : MemLp f r cylVol :=
    memLp_cylVol (Complex.continuous_ofReal.comp (continuous_const.mul cont_z.abs).sqrt)
  refine ⟨scalarOp f, mmaps_scalarOp hm, ?_⟩
  have he : (fun q => conj (f q)) = f := by ext; simp [f]
  rw [dist_mul, dag_scalarOp, he, scalarOp_mul_scalarOp hm hm]
  congr 1
  funext q
  simp only [f, ← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hp (abs_nonneg _))]

theorem dist_est {p c : ℝ} (hp : 0 ≤ p) {Y : COp I J} (hm : MMaps 1 1 Y)
    (h : MBd 1 1 (Y + p • L Y + (p • L Y + p • p • L (L Y))) c) :
    MBd 1 1 (Y + p • (distOp ⊚ Y)) c := by
  obtain ⟨C, hC, eC⟩ := dist_sq (I := J) hp
  obtain ⟨D, hD, eD⟩ := dist_sq (I := I) hp
  rw [show Y + p • (distOp ⊚ Y) = (1 + p • distOp) ⊚ Y by rw [MatOp.add_mul, MatOp.smul_mul, MatOp.one_mul]]
  refine MBd.sylvPair_square ?_ hm hC hD (by rw [eC]) eD
  have e (W : COp I J) : sylvPair (1 + p • distOp) (p • distOp) W = W + p • L W := by
    rw [sylvPair, L, MatOp.add_mul, MatOp.one_mul, MatOp.smul_mul, MatOp.mul_smul,
      smul_add, add_assoc]
  have e' : L (Y + p • L Y) = L Y + p • L (L Y) := by
    simp only [L, MatOp.mul_add, MatOp.add_mul, MatOp.smul_mul, MatOp.mul_smul, smul_add]
    abel
  rw [e, e, e', smul_add]
  exact h

end

/-! ### The dyadic localization

Dyadic cutoff on the input temporal frequency magnitude. Order
estimates applied to a dyadic piece give arbitrary Sobolev estimates
with the corresponding power of the dyadic frequency (`piece_shift`),
and conversely by dyadic resummation. Our dyadic pieces include a
conjugation by temporal weights to express the estimates on L². This
whole operation commutes with `|z|`. Thus we can apply the above
reasoning to each dyadic piece. The result is that order estimates for
`Y`, `L Y`, `L (L Y)`, improving by 1 at each step, imply the improved
order for `|z| Y` (`shift_gain`).
-/

def rad (k : ℕ) : ℝ := 2 ^ k

theorem rad_pos (k) : 0 < rad k := pow_pos zero_lt_two _

section

variable [Period]

variable (s t : ℝ) (k : ℕ) (Y : COp I J)

section
omit [Fintype I] [Fintype J]

def index (n : ℤ) := (exists_nat_pow_near (one_le_tlam n) one_lt_two).choose

def band (k : ℕ) : COp I I := .diag fun i => if k = index i.1.1 then 1 else 0

theorem band_mb (r s : ℝ) (k : ℕ) :
    MBd (temp r) (temp s) (band (I := I) k) (2 ^ |s-r| * rad k ^ (s-r)) := by
  have hp := rad_pos k
  apply MBd.diag (by positivity)
  intro i
  rw [temp_apply, temp_apply]
  have hl : 0 < tlam i.1.1 := zero_lt_one.trans_le (one_le_tlam _)
  split
  next he =>
    have hb : rad k ≤ tlam i.1.1 ∧ tlam i.1.1 < rad k * 2 := by
      rw [he, rad, ← pow_succ]
      exact (exists_nat_pow_near (one_le_tlam _) one_lt_two).choose_spec
    rw [norm_one, mul_one, ← div_le_iff₀ (by positivity), ← Real.rpow_sub hl,
      ← div_le_iff₀ (by positivity), ← Real.div_rpow hl.le hp.le]
    calc
      _ ≤ (tlam i.1.1 / rad k) ^ |s-r| :=
        Real.rpow_le_rpow_of_exponent_le ((one_le_div hp).mpr hb.1) (le_abs_self _)
      _ ≤ _ := Real.rpow_le_rpow (by positivity) ((div_le_iff₀' hp).mpr hb.2.le) (abs_nonneg _)
  next =>
    rw [norm_zero, mul_zero]
    positivity

theorem band_sum (Y : COp I J) : ∑' k, Y ⊚ band k = Y := by
  apply HasSum.tsum_eq
  refine MatOp.hasSum_iff.mpr fun j i => ?_
  simp only [band, MatOp.mul_diag_get, mul_ite, mul_one, mul_zero]
  exact hasSum_ite_eq _ _

/-- Normalize an input dyadic piece with temporal weights. -/
def piece (s t : ℝ) (k : ℕ) (Y : COp I J) :=
  MatOp.weight (temp t) ⊚ (Y ⊚ band k) ⊚ MatOp.weight (temp s)⁻¹

theorem piece_mb {c} :
    MBd 1 1 (piece s t k Y) c ↔ MBd (temp s) (temp t) (Y ⊚ band k) c := by
  constructor
  · intro h
    have hi := MBd.weight (I := CIdx × I) (temp s) 1
    have hj := MBd.weight (I := CIdx × J) (temp t)⁻¹ (temp t)
    rw [mul_inv_cancel] at hj
    rw [one_mul] at hi
    have f := (hj.mul h).mul hi
    erw [piece, ← MatOp.diag_mul_assoc, MatOp.weight_mul_weight, inv_mul_cancel,
      MatOp.weight_one, MatOp.one_mul, MatOp.mul_assoc_diag, MatOp.weight_mul_weight,
      inv_mul_cancel, MatOp.weight_one, MatOp.mul_one, one_mul, mul_one] at f
    exact f
  · intro h
    have hi := MBd.weight (I := CIdx × I) (temp s)⁻¹ (temp s)
    have hj := MBd.weight (I := CIdx × J) (temp t) 1
    rw [mul_inv_cancel] at hi
    rw [one_mul] at hj
    simpa only [mul_one, one_mul, piece] using hj.mul (h.mul hi)

end

variable [Powers]

theorem dist_diag (d : Arr (CIdx × I)) (h : ∀ j i, j.1.1 = i.1.1 → d j = d i) :
    distOp ⊚ MatOp.diag d = MatOp.diag d ⊚ distOp := by
  suffices u : ∀ s, sidePower s 1 ⊚ MatOp.diag d = MatOp.diag d ⊚ sidePower s 1 by
    rw [distOp, MatOp.sub_mul, MatOp.mul_sub, u, u]
  intro s
  ext j i
  rw [MatOp.mul_diag_get, MatOp.diag_mul_get]
  by_cases he : (sidePower s 1).get j i = 0
  · simp [he]
  · rw [h j i (sidePower_same_time _ _ he), mul_comm]

omit [Fintype I] in
theorem dist_piece : distOp ⊚ piece s t k Y = piece s t k (distOp ⊚ Y) := by
  simp only [piece, MatOp.weight_eq, band]
  rw [← MatOp.mul_diag_assoc, dist_diag, MatOp.diag_mul_assoc,
    ← MatOp.mul_assoc_diag distOp, ← MatOp.mul_assoc_diag distOp]
  intro j i h
  simp [temp_apply, h]

theorem L_piece : L (piece s t k Y) = piece s t k (L Y) := by
  have e : piece s t k Y ⊚ distOp = piece s t k (Y ⊚ distOp) := by
    simp only [piece, band, MatOp.weight_eq]
    rw [MatOp.diag_mul_assoc, MatOp.mul_diag_assoc, ← dist_diag, ← MatOp.mul_assoc_diag,
      MatOp.mul_diag_assoc, ← dist_diag, ← MatOp.mul_assoc_diag Y]
    · intro j i h; rw [h]
    · intro j i h; simp [temp_apply, h]
  rw [L, dist_piece, e, L]
  simp only [piece, MatOp.mul_add, MatOp.add_mul]

end

section

variable [HPeriod]

section

omit [Fintype I] [Fintype J]

theorem piece_omb {s t} {k : Hy ℕ} :
    OMB b 1 1 (piece s t k X) A ↔ OMB b (temp s) (temp t) (X ⊚ band k) A := by
  constructor
  · rintro ⟨d, hd, hd'⟩
    exact ⟨d, hd.mono ((piece_mb _ _ _ _).mp), hd'⟩
  · rintro ⟨d, hd, hd'⟩
    exact ⟨d, hd.mono ((piece_mb _ _ _ _).mpr), hd'⟩

omit [HPeriod] in
theorem scale_iff {r r' : ℝ} {k : Hy ℕ} (he : 1 + r = r') :
    OMB b 1 1 (rad k • X) (A * rad k ^ r') ↔ OMB b 1 1 X (A * rad k ^ r) := by
  subst r'
  simp only [Real.rpow_add (rad_pos _), Real.rpow_one, mul_left_comm _ (rad _)]
  constructor
  · intro h
    have g := h.rsmul (Budget.Bound.refl (rad k)⁻¹)
    simpa only [inv_smul_smul₀ (rad_pos _).ne', inv_mul_cancel_left₀ (rad_pos _).ne'] using g
  · intro h
    exact h.rsmul (.refl _)

theorem piece_shift (h : Shift b A m .T .T X) (s t : ℝ) (k : Hy ℕ) :
    OMB b 1 1 (piece s t k X) (A * rad k ^ (t+m-s)) := by
  refine piece_omb.mpr ((h.bound t).mul ?_)
  exact (RMB.of_mbd (.of_forall (band_mb _ _ _))).trans (b.of_bound (.const_mul _ .rfl))

end

variable [Powers] [BaseAPI]

theorem piece_gain (h : Shift b A m .T .T X)
    (h₁ : Shift b A (m-1) .T .T (L X))
    (h₂ : Shift b A (m-1-1) .T .T (L (L X)))
    (s t : ℝ) (k : Hy ℕ) :
    OMB b (temp s) (temp t) ((distOp ⊚ X) ⊚ band k) (A * rad k ^ (t+(m-1)-s)) := by
  let Y : Hy (COp I J) := piece s t k X
  let c : Hy ℝ := A * rad k ^ (t+m-s)
  have h0 : OMB b 1 1 Y c := piece_shift h s t k
  have h1 : OMB b 1 1 (rad k • L Y) c := by
    simp only [Y, L_piece, c]
    exact (scale_iff (by ring)).mpr (piece_shift h₁ s t k)
  have h2 : OMB b 1 1 (rad k • rad k • L (L Y)) c := by
    simp only [Y, L_piece, c]
    refine (scale_iff (r := t+(m-1)-s) (by ring)).mpr ?_
    exact (scale_iff (by ring)).mpr (piece_shift h₂ s t k)
  have he : OMB b 1 1 (Y + rad k • (distOp ⊚ Y)) c := by
    obtain ⟨d, hd, hd'⟩ := (h0.add h1).add (h1.add h2)
    refine ⟨d, ?_, hd'⟩
    filter_upwards [h0.maps, hd] with _ hm hu
    exact dist_est (rad_pos _).le hm hu
  have hu := he.sub h0
  simp only [add_sub_cancel_left, Y, dist_piece, c] at hu
  exact piece_omb.mp ((scale_iff (by ring)).mp hu)

theorem shift_gain (h : Shift b A m .T .T X)
    (h₁ : Shift b A (m-1) .T .T (L X))
    (h₂ : Shift b A (m-1-1) .T .T (L (L X))) :
    Shift b A (m-1) .T .T (distOp ⊚ X) := by
  constructor
  intro s
  have hs : OMSeries b (temp (s+(m-1))) (temp s) (fun k => (distOp ⊚ X) ⊚ band k) A := by
    refine RMSeries.dyad one_lt_two (fun k u _ v _ => ?_)
    have hp := piece_gain h h₁ h₂ (s+(m-1)+u) (s+v) k
    simp only [show s+v+(m-1)-(s+(m-1)+u) = v-u by ring] at hp
    exact hp
  exact hs.tsum.congr (.of_forall (band_sum _))

end

/-! ### Applied to crossing -/

def block [Period] (X : COp I J) := sidePower true 0 ⊚ X ⊚ sidePower false 0

section

variable [Period] [Powers]

theorem dist_true : distOp (I := I) ⊚ sidePower true 0 = sidePower true 1 := by
  erw [distOp, MatOp.sub_mul, sidePower_mul_not false, sidePower_mul, sub_zero]

theorem dist_false : sidePower false 0 ⊚ distOp (I := I) = -sidePower false 1 := by
  erw [distOp, MatOp.mul_sub, sidePower_mul_not false, sidePower_mul, zero_sub]

end

section

variable [SeamCore.Commute] [RoughAPI] [HPeriod]

theorem ready (s k) : Ready Lane.T.dom Lane.T.dom (sidePower (I := I) s k) :=
  (rough_sidePower (b := Budget.base) s k).ready

theorem ready_dist : Ready Lane.T.dom Lane.T.dom (distOp (I := I)) :=
  (ready true 1).sub (ready false 1)

theorem rough_block (h : Rough b A m .T .T X) : Rough b A m .T .T (block X) := by
  simp only [block]
  simpa using (rough_sidePower true 0).mul (h.mul (rough_sidePower false 0))

variable [Powers]

theorem dist_left (h : Rough b A m .T .T X) :
    Ev (distOp ⊚ block X = sidePower true 1 ⊚ X ⊚ sidePower false 0) := by
  filter_upwards [ready_dist.mul_assoc (ready true 0) (h.ready.mul (ready false 0))] with _ e
  rw [block, ← e, dist_true]

theorem dist_right (h : Rough b A m .T .T X) :
    Ev (block X ⊚ distOp = -(sidePower true 0 ⊚ X ⊚ sidePower false 1)) := by
  filter_upwards [(ready true 0).mul_assoc (h.ready.mul (ready false 0)) ready_dist,
    h.ready.mul_assoc (ready false 0) ready_dist] with _ e f
  rw [block, e, f, dist_false, MatOp.mul_neg, MatOp.mul_neg]

theorem L_block (h : Rough b A m .T .T X) :
    Ev (block (wallOp ⊚ X - X ⊚ wallOp) = L (block X)) := by
  have z (I : Type) [Fintype I] : Ready Lane.T.dom Lane.T.dom (wallOp (I := I)) :=
    (Rough.wallOp (b := b)).ready
  filter_upwards [dist_left h, dist_right h, (z J).mul_assoc h.ready (ready false 0),
    (ready true 0).mul_assoc (z J) (h.ready.mul (ready false 0)),
    h.ready.mul_assoc (z I) (ready false 0)] with _ el er e f g
  have p := sidePower_wallOp_pow (I := J) true 0 1
  have q := wallOp_pow_sidePower (I := I) false 1 0
  rw [MatOp.pow_one] at p q
  rw [L, el, er, block, MatOp.sub_mul, MatOp.mul_sub, e, ← f, g, p, q, sub_eq_add_neg]

theorem L_order (h : Rough b A m .T .T X) :
    Shift b A (m-1) .T .T (L (block X)) :=
  (rough_block h.comm_wallOp).shift.congr (L_block h)

variable [BaseAPI]

theorem left_order (h : Rough b A m .T .T X) :
    Shift b A (m-1) .T .T (distOp ⊚ block X) := by
  refine shift_gain (rough_block h).shift (L_order h) ((L_order h.comm_wallOp).congr ?_)
  filter_upwards [L_block h] with _ e
  rw [e]

theorem step_shift (h : Rough b A m .T .T X) (s : Bool) :
    Shift b A (m-1) .T .T (sidePower s 0 ⊚ X ⊚ sidePower (!s) 1) := by
  cases s
  · apply ((left_order h.dag).congr (dist_left h.dag)).dag.congr
    filter_upwards [(ready false 0).mul_assoc h.ready (ready true 1)] with _ e
    rw [MatOp.dag_mul, MatOp.dag_mul, dag_pow, MatOp.dag_dag, dag_pow, e]
    rfl
  · apply ((left_order h).sub (L_order h)).congr
    filter_upwards [dist_right h] with _ e
    rw [L, e, ← sub_eq_add_neg, sub_sub_cancel]
    rfl

/-! ### Closure under probing

We have the `Shift` estimate for `(1₊) X (1₋ z)`.
Application of a valid probe to such a term gives another such term:
the probe on the left multiplier gives zero; on the right multiplier
it maintains the same form up to a smooth coefficient (and for a
positive gain probe, vanishes). Thus we can promote the estimate to
`Rough`. Finally we iterate the result for higher powers of `z`.
-/

omit [Powers] [BaseAPI] in
theorem step_ad {p : Probe} (h : Rough b A m .T .T X) (hp : p.Valid true b) (s : Bool) :
    ∃ Y : Hy (COp I J), Rough b A (m - p.gain) .T .T Y ∧
      Ev (p.ad (sidePower s 0 ⊚ X ⊚ sidePower (!s) 1) =
        sidePower s 0 ⊚ Y ⊚ sidePower (!s) 1) := by
  obtain ⟨f, hf, hz, he⟩ := hp.ad_sidePower (I := I) (!s) 1
  refine ⟨p.ad X + X ⊚ scalarOp f, (h.ad hp).add ?_, ?_⟩
  · by_cases hg : 0 < p.gain
    · apply Rough.zero.congr
      filter_upwards [hz hg] with _ e
      simp [e]
    have hh : Rough b A m .T .T (X ⊚ scalarOp f) := by simpa using h.mul hf.rough_scalarOp
    exact hh.order (by linarith)
  · filter_upwards [p.ad_mul (hp.ready _) (hp.ready _) (hp.ready _)
        (ready s 0) (h.ready.mul (ready (!s) 1)),
      p.ad_mul (hp.ready _) (hp.ready _) (hp.ready _) h.ready (ready (!s) 1),
      hp.ad_sidePower_zero (I := J) s, he,
      h.ready.mul_assoc hf.rough_scalarOp.ready (ready (!s) 1)] with _ e1 e2 e3 e4 e5
    rw [e1, e2, e3, e4, MatOp.zero_mul, zero_add, ← e5, MatOp.add_mul]

theorem step (h : Rough b A m .T .T X) (s : Bool) :
    Rough b A (m-1) .T .T (sidePower s 0 ⊚ X ⊚ sidePower (!s) 1) := by
  refine Adic.of_stable
    (fun c n Y => ∃ W : Hy (COp I J), Rough c A (n+1) .T .T W ∧
      Ev (sidePower s 0 ⊚ W ⊚ sidePower (!s) 1 = Y)) ?_ ?_ ?_
  · rintro c _ n Y ⟨W, hW, he⟩
    simpa using (step_shift hW s).congr he
  · rintro c _ n Y ⟨W, hW, he⟩ p hp
    obtain ⟨Z, hZ, eZ⟩ := step_ad hW hp s
    refine ⟨Z, by rw [sub_add_eq_add_sub]; exact hZ, ?_⟩
    filter_upwards [he, eZ] with _ he eZ
    rw [← he, eZ]
  · exact fun hc => ⟨X, by simpa using h.mono_budget hc, .of_forall rfl⟩

theorem cross_all (h : Rough b A m .T .T X) (s : Bool) (k : ℕ) :
    Rough b A (m-k) .T .T (sidePower s 0 ⊚ X ⊚ sidePower (!s) k) := by
  induction k with
  | zero =>
    simpa using (rough_sidePower s 0).mul (h.mul (rough_sidePower (!s) 0))
  | succ k ih =>
    rw [Nat.cast_succ, ← sub_sub]
    apply (step ih s).congr
    filter_upwards [(ready s 0).mul_assoc (h.ready.mul (ready (!s) k)) (ready (!s) 1),
      h.ready.mul_assoc (ready (!s) k) (ready (!s) 1),
      (ready s 0).mul_assoc (ready s 0) (h.ready.mul (ready (!s) (k+1)))] with _ e f g
    rw [e, f, sidePower_mul, ← g, sidePower_mul]

end

public theorem makeSeamFloorAPI [BaseAPI] [LocalGeoAPI] [RoughAPI] : SeamFloorAPI := by
  have hp := makePowers
  have hc := makeCommute
  exact ⟨hp, hc, ⟨cross_all⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.SeamFloor.makeSeamFloorAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SeamFloor
