module

public import OAI.Analysis.PotentialTheory.BiotSavart.Riesz
public import OAI.Analysis.Calculus.JetBounds.Derivative
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Estimates on Riesz kernels and their tails -/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.PotentialTheory

public noncomputable section

open Set Metric _root_.MeasureTheory Filter
open scoped Topology ContDiff

namespace BiotSavart.KernelProof

open scoped FastNormed FastVector

section Radial
variable {d : ℕ} [NeZero d]

private theorem radial_aux (x : V d) (s : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) {A : ℝ}
    (h : IntegrableOn (fun t => t ^ (s - 1)) (S ∩ Ioi 0) ∧
      ∫ t in S ∩ Ioi 0, t ^ (s - 1) = A) :
    IntegrableOn (fun y => dist x y ^ (s - (d : ℝ))) ((dist x) ⁻¹' S) ∧
    ∫ y in ((dist x) ⁻¹' S), dist x y ^ (s - (d : ℝ)) = shellC d * A := by
  let f := S.indicator (fun t => t ^ (s - (d : ℝ)))
  have hpow (t : ℝ) (ht : 0 < t) :
      t ^ (d - 1) * f t = S.indicator (fun t => t ^ (s - 1)) t := by
    by_cases h' : t ∈ S
    · simp only [f, h', indicator_of_mem]
      rw [← Real.rpow_natCast, ← Real.rpow_add ht, Nat.cast_sub (NeZero.one_le), Nat.cast_one]
      congr 1
      ring
    · simp [f, h']
  have hrank : Module.finrank ℝ (V d) = d := by simp [V]
  have hmeas : MeasurableSet ((dist x) ⁻¹' S) := hS.preimage (by fun_prop)
  have hrew :
      ((dist x) ⁻¹' S).indicator (fun y => dist x y ^ (s - (d : ℝ))) =
      fun y => f ‖x - y‖ := by
    ext y
    simp only [f, ← dist_eq_norm_sub]; rfl
  rw [← integrable_indicator_iff hmeas, ← integral_indicator hmeas, hrew]
  constructor
  · have ht : Integrable (fun y : V d => f ‖y‖) := by
      rw [integrable_fun_norm_addHaar, hrank]
      have : IntegrableOn (S.indicator fun t => t ^ (s - 1)) (Ioi 0) := by
        rw [IntegrableOn, integrable_indicator_iff hS, IntegrableOn,
          Measure.restrict_restrict hS]
        exact h.1
      exact this.congr_fun (fun t ht => (hpow t ht).symm) measurableSet_Ioi
    exact ht.comp_sub_left x
  · rw [integral_sub_left_eq_self (fun y => f ‖y‖),
      integral_fun_norm_addHaar, hrank]
    simp only [nsmul_eq_mul, smul_eq_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpow, setIntegral_indicator hS,
      inter_comm, h.2, shellC, mul_assoc]

end Radial

open intervalIntegral in
theorem shell (d) : RieszTheory.Shell d where
  shellC_pos := by
    intro hd
    exact mul_pos (Nat.cast_pos.mpr (NeZero.pos _))
      (ENNReal.toReal_pos (measure_ball_pos volume (0 : V d) zero_lt_one).ne'
        measure_ball_lt_top.ne)
  ball_power hs hR x := by
    rename_i s R
    have : closedBall x R = (dist x) ⁻¹' Iic R :=
      Set.ext fun y => mem_closedBall'
    rw [this]
    apply radial_aux x s measurableSet_Iic
    rw [Iic_inter_Ioi, ← integral_of_le hR.le]
    have hs' : -1 < s - 1 := by simpa using sub_lt_sub_right hs 1
    refine ⟨(intervalIntegrable_rpow' hs').1, ?_⟩
    rw [integral_rpow (.inl hs'), sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]
  exterior_power hs hr x := by
    rename_i s r
    have : (ball x r)ᶜ = (dist x) ⁻¹' Ici r := by
      ext y; rw [mem_compl_iff, mem_ball', not_lt]; rfl
    rw [this]
    apply radial_aux x s measurableSet_Ici
    rw [inter_eq_self_of_subset_left (show Ici r ⊆ Ioi 0 from fun t ht => hr.trans_le ht),
      IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    have hs' : s - 1 < -1 := by simpa using sub_lt_sub_right hs 1
    refine ⟨integrableOn_Ioi_rpow_of_lt hs' hr, ?_⟩
    rw [integral_Ioi_rpow_of_lt hs' hr, sub_add_cancel, div_neg, neg_div]
  annulus_power s r R hr hR x := by
    have : closedBall x R \ ball x r = (dist x) ⁻¹' Icc r R := by
      ext y
      rw [Set.mem_sdiff, mem_closedBall', mem_ball', not_lt, and_comm]
      rfl
    rw [this]
    apply radial_aux x s measurableSet_Icc
    rw [inter_eq_self_of_subset_left
      (show Icc r R ⊆ Ioi 0 from fun t ht => hr.trans_le ht.1), IntegrableOn,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← integral_of_le hR]
    have h : (0 : ℝ) ∉ uIcc r R := by
      rw [uIcc_of_le hR]
      exact fun h => hr.not_ge h.1
    refine ⟨(intervalIntegrable_rpow (.inr h)).1, ?_⟩
    split
    · subst s
      simp only [zero_sub, Real.rpow_neg_one]
      exact integral_inv_of_pos hr (hr.trans_le hR)
    · rename_i hs
      rw [integral_rpow (.inr ⟨by simpa using hs, h⟩), sub_add_cancel]

attribute [local instance] shell

section Kernel
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s C : ℝ} {K : ℝ → V d → E} (h : RieszBound s C K)

include h

private theorem pos : 0 < C := zero_lt_one.trans_le h.one_le

private theorem smooth (L) {x} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (K L) x :=
  contDiffAt_infty.mpr fun n => (h.jetNorm L hx n).smooth

private theorem near_eventually {L x} (hx : L ≤ 0 ∨ ‖x‖ < L / 4) :
    K L =ᶠ[𝓝 x] K 0 := by
  rcases hx with hL | hx
  · exact Eventually.of_forall fun _ => h.near (.inl hL)
  · filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact h.near (.inr hy)

private theorem far_eventually {L} (hL : 0 < L) {x} (hx : 3 * L / 8 < ‖x‖) :
    K L =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact h.far hL hy

private theorem near_zero (L) : K L =ᶠ[𝓝 0] K 0 :=
  near_eventually h (or_iff_not_imp_left.mpr fun hL => by simpa using
    (div_pos (not_le.mp hL) (by norm_num : (0 : ℝ) < 4)))

private theorem deriv_bound : RieszBound (s - 1) (64 * C ^ 2) (fun L => fderiv ℝ (K L)) where
  one_le := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.one_le)
  jetNorm L x hx k := by
    have hx' := norm_pos_iff.mpr hx
    have hC := pos h
    have hj := (h.jetNorm L hx (k + 1)).fderiv_quarter (by positivity)
    refine (hj.shrink ?_).weaken ?_
    · rw [div_div]
      exact div_le_div_of_nonneg_left hx'.le (by positivity) (by nlinarith only [h.one_le])
    · rw [sub_right_comm, Real.rpow_sub_one hx'.ne']
      calc
        _ = 4 * C ^ 2 * (‖x‖ ^ (s - (d : ℝ)) / ‖x‖) := by field_simp
        _ ≤ _ := by gcongr; norm_num
  near hx := (near_eventually h hx).fderiv_eq
  far hL hx := by simpa using (far_eventually h hL hx).fderiv_eq (𝕜 := ℝ)

theorem tail_near_zero (L r) :
    kernelTail K L r =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [near_zero h L, near_zero h r] with x hx hx'
  exact sub_eq_zero.mpr (hx.trans hx'.symm)

private theorem tail_smooth (L r) : ContDiff ℝ ∞ (kernelTail K L r) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (tail_near_zero h L r)
  · exact (smooth h L hx).sub (smooth h r hx)

private theorem tail_zero_lt {L r} (hr : L ≤ 0 ∨ r ≤ L) {x} (hx : ‖x‖ < r / 4) :
    kernelTail K L r x = 0 := by
  have hx' : L ≤ 0 ∨ ‖x‖ < L / 4 := hr.imp_right fun h => hx.trans_le (by gcongr)
  exact sub_eq_zero.mpr ((h.near hx').trans (h.near (.inr hx)).symm)

private theorem tail_zero {L r} (hr : L ≤ 0 ∨ r ≤ L) {x} (hx : ‖x‖ ≤ r / 4) :
    kernelTail K L r x = 0 := by
  by_cases hx0 : x = 0
  · subst x
    exact (tail_near_zero h L r).self_of_nhds
  have hx' : x ∈ closure (ball 0 (r / 4)) := by
    have : 0 < r / 4 := (norm_pos_iff.mpr hx0).trans_le hx
    rwa [closure_ball _ this.ne', mem_closedBall_zero_iff]
  exact closure_minimal (fun y hy => tail_zero_lt h hr (mem_ball_zero_iff.mp hy))
    (isClosed_eq (tail_smooth h L r).continuous continuous_const) hx'

theorem tail_jetNorm_basic (L r x k) :
    JetBoundAt k 2 (‖x‖ / C) (kernelTail K L r) x (2 * C * ‖x‖ ^ (s - (d : ℝ))) := by
  by_cases hx : x = 0
  · subst x
    have hC := pos h
    exact (JetBoundAt.zero.congr (tail_near_zero h L r)).weaken (by positivity)
  · rw [mul_assoc, two_mul]
    exact (h.jetNorm L hx k).sub (h.jetNorm r hx k)

theorem tail_size (L r x) :
    ‖kernelTail K L r x‖ ≤ 2 * C * ‖x‖ ^ (s - (d : ℝ)) :=
  (tail_jetNorm_basic h L r x 0).norm_le

theorem reaches {L} (hL : 0 < L) : tsupport (K L) ⊆ closedBall 0 (3 * L / 8) :=
  closure_minimal (fun _ hx => mem_closedBall_zero_iff.mpr <|
    le_of_not_gt fun h' => hx (h.far hL h')) isClosed_closedBall

omit h in
theorem kernel : RieszTheory.Kernel s C K where
  pos := pos
  norm_le h L _ hx := (h.jetNorm L hx 0).norm_le
  smooth := smooth
  near_le h _ x hx := (sub_eq_zero.mp (tail_zero h (.inl le_rfl) hx)).symm
  hasCompactSupport h _ hL :=
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) (reaches h hL)
  fderiv := deriv_bound
  tail_smooth := tail_smooth
  tail_zero h _ _ _ hr hx := tail_zero h hr hx
  tail_jetNorm h L r hr x k := by
    rcases lt_or_ge ‖x‖ (r / 4) with hx | hx
    · have hC := pos h
      have hloc : kernelTail K L r =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
        exact tail_zero_lt h hr hy
      exact (JetBoundAt.zero.congr hloc).weaken (by positivity)
    · rw [max_eq_left hx]
      exact tail_jetNorm_basic h L r x k
  locallyIntegrable h hs L := by
    by_cases hd : d = 0
    · subst d
      exact continuous_of_discreteTopology.locallyIntegrable
    have : NeZero d := ⟨hd⟩
    have hc : ContinuousOn (K L) {0}ᶜ :=
      fun _ hx => (smooth h L hx).continuousAt.continuousWithinAt
    have hm : AEStronglyMeasurable (K L) volume := by
      rw [← restrict_compl_singleton (μ := volume) (0 : V d)]
      exact hc.aestronglyMeasurable (measurableSet_singleton 0).compl
    rw [locallyIntegrable_iff]
    intro B hB
    obtain ⟨R, hR, hBR⟩ := hB.isBounded.subset_closedBall_lt 0 0
    refine (((ball_power hs hR 0).1.mono_set hBR).const_mul C).mono'
      hm.restrict (ae_restrict_of_ae ?_)
    filter_upwards [volume.ae_ne 0] with x hx
    rw [dist_zero_left]
    exact (h.jetNorm L hx 0).norm_le

end Kernel

attribute [local instance] kernel

section Closure
variable {d : ℕ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s C : ℝ} {K : ℝ → V d → E}

theorem bound_map (h : RieszBound s C K) (T : E →L[ℝ] F) {C'}
    (hc : C ≤ C') (ht : ‖T‖ * C ≤ C') :
    RieszBound s C' (fun L x => T (K L x)) where
  one_le := h.one_le.trans hc
  jetNorm L x hx k := (((h.jetNorm L hx k).shrink
    (div_le_div_of_nonneg_left (norm_nonneg x) h.pos hc)).map T).weaken (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht (by positivity))
  near hx := by rw [h.near hx]
  far hL hx := by rw [h.far hL hx, map_zero]

theorem bound_map_one (h : RieszBound s C K) (T : E →L[ℝ] F) (ht : ‖T‖ ≤ 1) :
    RieszBound s C (fun L x => T (K L x)) :=
  bound_map h T le_rfl (mul_le_of_le_one_left h.pos.le ht)

theorem bound_mono (h : RieszBound s C K) {C'} (hc : C ≤ C') :
    RieszBound s C' K :=
  bound_map h (ContinuousLinearMap.id ℝ E) hc
    ((mul_le_of_le_one_left h.pos.le (ContinuousLinearMap.norm_id_le ..)).trans hc)

private theorem bound_map_iso (h : RieszBound s C K) (T : E →ₗᵢ[ℝ] F) :
    RieszBound s C (fun L x => T (K L x)) :=
  bound_map_one h T.toContinuousLinearMap T.norm_toContinuousLinearMap_le

theorem kd_bound {K : ℝ → V d → E →L[ℝ] F} (h : RieszBound s C K) :
    RieszBound (s - 1) (64 * C ^ 2) (fun L => kd (K L)) := by
  exact bound_map_iso (F := E →L[ℝ] V d →L[ℝ] F) h.fderiv
    (ContinuousLinearMap.flipₗᵢ ℝ (V d) E F).toLinearIsometry

theorem fderiv_tail (h : RieszBound s C K) (L r x) :
    fderiv ℝ (kernelTail K L r) x =
      kernelTail (fun L => fderiv ℝ (K L)) L r x := by
  by_cases hx : x = 0
  · subst x
    rw [(tail_near_zero h L r).fderiv_eq, (tail_near_zero h.fderiv L r).self_of_nhds]
    simp
  · exact fderiv_sub ((h.smooth _ hx).differentiableAt (by simp))
      ((h.smooth _ hx).differentiableAt (by simp))

theorem kd_tail {K : ℝ → V d → E →L[ℝ] F} (h : RieszBound s C K) (L r) :
    kd (kernelTail K L r) = kernelTail (fun L => kd (K L)) L r := by
  funext x
  unfold kd
  rw [fderiv_tail h]
  rfl

end Closure

/-!
Majorants are a bookkeeping device for estimating integrals. The main examples
below are the weights supported in radial regions. -/

section Majorants
variable {d : ℕ} {E : Type} [NormedAddCommGroup E]

structure Major (w : V d → ℝ) (A : ℝ) : Prop where
  nonneg (x) : 0 ≤ w x
  int : Integrable w
  mass : ∫ y, w y ≤ A

namespace Major

variable {w : V d → ℝ} {A B : ℝ} {f : V d → E}

theorem weaken (h : Major w A) (hAB : A ≤ B) : Major w B :=
  ⟨h.nonneg, h.int, h.mass.trans hAB⟩

theorem mul (h : Major w A) {c : ℝ} (hc : 0 ≤ c) :
    Major (fun y => c * w y) (c * A) :=
  ⟨fun y => mul_nonneg hc (h.nonneg y), h.int.const_mul _, by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.mass hc⟩

theorem bound_on [NeZero d] [NormedSpace ℝ E] (h : Major w A) (x : V d)
    (hf : ∀ y, x ≠ y → f y ≠ 0 → ‖f y‖ ≤ w y) :
    ‖∫ y, f y‖ ≤ A := by
  refine (norm_integral_le_of_norm_le h.int ?_).trans h.mass
  filter_upwards [volume.ae_ne x] with y hy
  by_cases hf0 : f y = 0
  · rw [hf0, norm_zero]; exact h.nonneg y
  · exact hf y hy.symm hf0

end Major

@[expose] def weight (s : ℝ) (x : V d) (S : Set (V d)) : V d → ℝ :=
  S.indicator (fun y => dist x y ^ (s - (d : ℝ)))

theorem weight_mem {s : ℝ} {x : V d} {S : Set (V d)} {y} (hy : y ∈ S) :
    weight s x S y = dist x y ^ (s - (d : ℝ)) :=
  indicator_of_mem hy _

private theorem major_weight {s : ℝ} {x : V d} {S : Set (V d)} {A}
    (hS : MeasurableSet S)
    (h : IntegrableOn (fun y => dist x y ^ (s - (d : ℝ))) S ∧
      ∫ y in S, dist x y ^ (s - (d : ℝ)) = A) :
    Major (weight s x S) A where
  nonneg := indicator_nonneg (fun _ _ => Real.rpow_nonneg dist_nonneg _)
  int := h.1.integrable_indicator hS
  mass := by rw [weight, integral_indicator hS, h.2]

variable [NeZero d]

theorem major_ball {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (x : V d) :
    Major (weight s x (closedBall x R)) (shellC d * (R ^ s / s)) :=
  major_weight measurableSet_closedBall (ball_power hs hR x)

theorem major_far {s r : ℝ} (hs : s < 0) (hr : 0 < r) (x : V d) :
    Major (weight s x (ball x r)ᶜ) (shellC d * (r ^ s / -s)) :=
  major_weight measurableSet_ball.compl (exterior_power hs hr x)

theorem major_log {r D : ℝ} (hr : 0 < r) (hD : r ≤ D) (x : V d) :
    Major (weight 0 x (closedBall x D \ ball x (r / 4)))
      (shellC d * (3 * (1 + Real.log (D / r)))) := by
  have hr' : r / 4 ≤ D := (div_le_self hr.le (by norm_num)).trans hD
  have hlog : 0 ≤ Real.log (D / r) := Real.log_nonneg ((one_le_div hr).mpr hD)
  refine (major_weight (measurableSet_closedBall.diff measurableSet_ball)
    (annulus_power 0 (by positivity) hr' x)).weaken ?_
  refine mul_le_mul_of_nonneg_left ?_ shellC_pos.le
  rw [ite_eq_left rfl, show D / (r / 4) = D / r * 4 by ring,
      Real.log_mul (div_pos (hr.trans_le hD) hr).ne' (by norm_num)]
  linarith only [hlog, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

end Majorants

/-! ### Interaction geometry -/

variable {d : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {s C L r t D : ℝ} {K : ℝ → V d → F} {f : V d → E} {x y : V d}

theorem sees_compact (h : SeesAtMost L D f x) : 0 < L ∨ HasCompactSupport f :=
  h.imp And.left (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x D))

theorem sees_mem (hs : SeesAtMost L D f x) (hy : y ∈ tsupport f)
    (hz : 0 < L → ‖x - y‖ ≤ 3 * L / 8) : y ∈ closedBall x D := by
  rcases hs with ⟨hL, hD⟩ | hs
  · rw [mem_closedBall', dist_eq_norm]
    exact (hz hL).trans hD
  · exact closure_minimal hs isClosed_closedBall hy

/-- Split at radius `t`. This is `r` unless the whole potential
is cut off at a shorter length. -/
structure Split (L r t : ℝ) : Prop where
  pos : 0 < t
  le : t ≤ r
  eq_or : L = t ∨ (r = t ∧ (L ≤ 0 ∨ t ≤ L))

theorem exists_split (L) (hr : 0 < r) : ∃ t, Split L r t := by
  by_cases h : L ≤ 0 ∨ r ≤ L
  · exact ⟨r, hr, le_rfl, .inr ⟨rfl, h⟩⟩
  push Not at h
  exact ⟨L, h.1, h.2.le, .inl rfl⟩

theorem Split.rpos (ht : Split L r t) : 0 < r := ht.pos.trans_le ht.le

theorem Split.full (hr : 0 < r) (hL : L ≤ 0 ∨ r ≤ L) : Split L r r :=
  ⟨hr, le_rfl, .inr ⟨rfl, hL⟩⟩

variable [NormedSpace ℝ F]

theorem Split.inner (ht : Split L r t) (h : RieszBound s C K)
    (hz : y ∈ tsupport (kernelTail K L t)) : r / 4 ≤ ‖y‖ := by
  refine closure_minimal ?_ (isClosed_le continuous_const continuous_norm) hz
  intro z hz'
  rw [Set.mem_ofPred_eq]
  refine le_of_not_gt fun h' => hz' ?_
  rcases ht.eq_or with rfl | ⟨rfl, hL⟩
  · exact sub_self _
  · exact h.tail_zero hL h'.le

theorem Split.outer (ht : Split L r t) (h : RieszBound s C K)
    (hz : y ∈ tsupport (kernelTail K L t)) (hL : 0 < L) : ‖y‖ ≤ 3 * L / 8 := by
  refine closure_minimal ?_ (isClosed_le continuous_norm continuous_const) hz
  intro z hz'
  rw [Set.mem_ofPred_eq]
  refine le_of_not_gt fun h' => hz' ?_
  rcases ht.eq_or with rfl | ⟨-, hr⟩
  · exact sub_self _
  · exact h.tail_far ht.pos (hr.resolve_left hL.not_ge) h'

theorem Split.annulus (ht : Split L r t) (h : RieszBound s C K)
    (hs : SeesAtMost L D f x)
    (hy : y ∈ tsupport f) (hz : x - y ∈ tsupport (kernelTail K L t)) :
    y ∈ closedBall x D \ ball x (r / 4) := by
  refine ⟨sees_mem hs hy (ht.outer h hz), ?_⟩
  rw [mem_ball', dist_eq_norm, not_lt]
  exact ht.inner h hz

/-- Contributing interactions are in both supports. -/
theorem interaction [NormedSpace ℝ E] {κ : V d → E →L[ℝ] F}
    (hy : κ (x - y) (f y) ≠ 0) :
    y ∈ tsupport f ∧ x - y ∈ tsupport κ :=
  ⟨subset_tsupport f (fun h' => hy (by rw [h', map_zero])),
    subset_tsupport κ (fun h' => hy (by rw [h']; rfl))⟩

/-! ### Estimating a kernel applied to a function with prescribed growth -/

variable [NormedSpace ℝ E] {α B : ℝ}

theorem apply_power {T : E →L[ℝ] F} {v : E} {r C p d' : ℝ} (hr : 0 < r)
    (h : ‖T‖ ≤ C * r ^ (p - d')) (hv : ‖v‖ ≤ B * r ^ α) :
    ‖T v‖ ≤ C * B * r ^ (p + α - d') := by
  apply (T.le_opNorm v).trans
  rw [add_sub_right_comm, Real.rpow_add hr, mul_mul_mul_comm]
  exact mul_le_mul h hv (norm_nonneg _) ((norm_nonneg T).trans h)

variable [NeZero d]

omit [NormedSpace ℝ E] in
theorem growth_nonneg {r} (hr : 0 < r)
    (hf : ∀ y ∈ closedBall x r, ‖f y‖ ≤ B * dist x y ^ α) :
    0 ≤ B := by
  have he : ∀ᶠ y in 𝓝[≠] x, y ∈ closedBall x r ∧ y ≠ x :=
    inter_mem (nhdsWithin_le_nhds (closedBall_mem_nhds x hr)) self_mem_nhdsWithin
  obtain ⟨y, hy, hne⟩ := he.exists
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf y hy))
    (Real.rpow_pos_of_pos (dist_pos.mpr hne.symm) _)

theorem growth_bound {K : ℝ → V d → E →L[ℝ] F} (h : RieszBound s C K)
    (hs : 0 < s + α) (hD : 0 < D) (hsees : SeesAtMost L D f x)
    (hg : ∀ y ∈ closedBall x D, ‖f y‖ ≤ B * dist x y ^ α) :
    ‖kconv (K L) f x‖ ≤ shellC d * C * (D ^ (s + α) / (s + α)) * B := by
  have hw := (major_ball hs hD x).mul (mul_nonneg h.pos.le (growth_nonneg hD hg))
  refine (hw.bound_on x ?_).trans_eq (by ring)
  intro y hy hne
  obtain ⟨hy', hz⟩ := interaction hne
  have hym := sees_mem hsees hy' (fun hL => mem_closedBall_zero_iff.mp (reaches h hL hz))
  rw [weight_mem hym]
  refine apply_power (dist_pos.mpr hy) ?_ (hg y hym)
  rw [dist_eq_norm]
  exact h.norm_le L (sub_ne_zero.mpr hy)

end BiotSavart.KernelProof

end

end OAI.Analysis.PotentialTheory
