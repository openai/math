module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod
import OAI.LieTheory.Langlands.DominatedJets.Parametric

/-!
# A radial averaging kernel

On a finite-dimensional vector space, the radial functional
`∫ t ∈ (0,1], t^(m+d) • ∫ x, k x • f (t • x)`
is given by integration against another Cᵐ kernel supported
in the same ball. Here d is the dimension.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set

namespace OAI.LieTheory.Langlands.Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k : E → ℝ} {m : ℕ} {R : ℝ}

/-- Class of kernels in the radius-R ball. -/
structure Kernel (m : ℕ) (R : ℝ) (k : E → ℝ) : Prop where
  diff : ContDiff ℝ m k
  supp : ∀ x, R < ‖x‖ → k x = 0

lemma Kernel.compact (hk : Kernel m R k) : HasCompactSupport k := by
  let := FiniteDimensional.proper_real E
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hx (hk.supp x h)

def piece (m : ℕ) (k : E → ℝ) (t : ℝ) (x : E) :=
  t ^ m • k (t⁻¹ • x)

def radial (m : ℕ) (k : E → ℝ) (x : E) :=
  ∫ t in Ioc 0 1, piece m k t x

omit [FiniteDimensional ℝ E] in
private lemma piece_zero (hk : Kernel m R k) {t : ℝ} (ht : t ∈ Ioc 0 1) {x : E}
    (hx : R < ‖x‖) : piece m k t x = 0 := by
  rw [piece, hk.supp, smul_zero]
  refine hx.trans_le ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.1.le)]
  exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ ht.1).mpr ht.2)

private lemma bound_piece_one (hk : Kernel m R k) {i : ℕ} (him : i ≤ m) :
    ∃ C, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, ‖iteratedFDeriv ℝ i (piece m k t) x‖ ≤ C := by
  have hi := hk.diff.of_le (Nat.cast_le.mpr him)
  obtain ⟨C, hC⟩ := (hk.compact.iteratedFDeriv i).exists_bound_of_continuous
    (hi.continuous_iteratedFDeriv le_rfl)
  refine ⟨C, fun t ht x => ?_⟩
  have hki : ContDiffAt ℝ i (fun y => k (t⁻¹ • y)) x := by
    fun_prop
  unfold piece
  rw [iteratedFDeriv_const_smul_apply' hki, iteratedFDeriv_comp_const_smul _ hi,
    smul_smul, inv_pow, ← pow_sub₀ t ht.1.ne' him, norm_smul,
    Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans (hC _)

lemma Kernel.radial (hk : Kernel m R k) : Kernel m R (radial m k) where
  diff := by
    refine DominatedJets.contDiff_integral ?_ (by simp)
    let : MeasurableSpace E := borel E
    let : BorelSpace E := ⟨rfl⟩
    have hkd := hk.diff
    refine ⟨.of_forall fun t => ?_, fun x => ?_, fun d hd x => ?_⟩
    · unfold piece
      fun_prop
    · apply Measurable.aestronglyMeasurable
      have hkm := hkd.continuous.measurable
      unfold piece
      fun_prop
    choose C hC using fun i : Fin (d + 1) =>
      bound_piece_one hk ((Nat.lt_succ_iff.mp i.isLt).trans (Nat.cast_le.mp hd))
    obtain ⟨B, hB⟩ := (finite_range C).bddAbove
    refine ⟨univ, univ_mem, fun _ => B, integrable_const _, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro y _ i hi
    exact (hC ⟨i, by omega⟩ t ht y).trans (hB (mem_range_self _))
  supp := by
    intro x hx
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact piece_zero hk ht hx

variable [MeasurableSpace E] [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

private lemma joint (hk : Kernel m R k) (hf : Continuous f) :
    Integrable (fun z : ℝ × E => piece m k z.1 z.2 • f z.2)
      ((volume.restrict (Ioc 0 1)).prod vol) := by
  obtain ⟨C, hC⟩ := bound_piece_one hk (Nat.zero_le m)
  let := FiniteDimensional.proper_real E
  let B := Metric.closedBall (0 : E) R
  have hb : Integrable (B.indicator fun x => C * ‖f x‖) vol :=
    (integrable_indicator_iff measurableSet_closedBall).mpr <|
      (continuous_const.mul hf.norm).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine (hb.comp_snd _).mono' ?_ ?_
  · refine AEStronglyMeasurable.smul ?_ (hf.comp continuous_snd).aestronglyMeasurable
    apply Measurable.aestronglyMeasurable
    have hkm := hk.diff.continuous.measurable
    unfold piece
    fun_prop
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with ⟨t, x⟩ ht
  change ‖piece m k t x • f x‖ ≤ B.indicator _ x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx, norm_smul]
    exact mul_le_mul_of_nonneg_right (by simpa using hC t ht x) (norm_nonneg _)
  · have hxR : R < ‖x‖ := by simpa [B] using hx
    rw [indicator_of_notMem hx, piece_zero hk ht hxR, zero_smul, norm_zero]

lemma radial_formula [CompleteSpace F] (hk : Kernel m R k) (hf : Continuous f) :
    (∫ t in Ioc (0 : ℝ) 1,
      t ^ (m + Module.finrank ℝ E) • ∫ x, k x • f (t • x) ∂vol) =
      ∫ x, radial m k x • f x ∂vol := by
  unfold radial
  simp_rw [← integral_smul_const]
  rw [← integral_integral_swap (joint vol hk hf)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [pow_add, mul_smul, ← vol.integral_comp_inv_smul_of_nonneg _ ht.1.le,
    ← integral_smul]
  simp_rw [smul_inv_smul₀ ht.1.ne', smul_smul]
  rfl

end OAI.LieTheory.Langlands.Radial
