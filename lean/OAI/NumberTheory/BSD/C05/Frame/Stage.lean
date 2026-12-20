module
public import OAI.NumberTheory.BSD.C05.Frame.Basic
public import OAI.NumberTheory.BSD.C05.Frame.StudioAPI

/-!
# Change of state and comparison geometry

* transport of comparison flags
* the defect (excess over Euclidean pairing)
* control of non-additivity by defect
* statistics monotone in the state
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.GFrame.Bench

open HeckeWeil.AR
open scoped BSD.GFrame.Studio.Fast

variable (B : Bench) (s : B.State)

lemma slope_nonneg : 0 ≤ B.slope s := size_nonneg _

lemma av_g_test (b) :
    av (base B.ι) (fun z => s.g (B.test b z)) = s.g (B.trace b) :=
  av_lm _ s.g.toLinearMap _

lemma defect_comm (v w) : B.defect s v w = B.defect s w v := by
  rw [defect, defect, wdot_comm, pair_comm]

lemma move_pc {s t : B.State} (r : Travel s t) (v) :
    r.move (B.pc s v) = B.pc t v :=
  r.move_push _

lemma defect_mono {s t : B.State} (r : Travel s t) (v w) :
    B.defect s v w ≤ B.defect t v w := by
  rw [defect, defect, ← B.move_pc r, ← B.move_pc r]
  exact sub_le_sub_right (r.le_pair_move ..) _

variable [Palette]

lemma ok_pc (v) : s.ok (B.pc s v) :=
  s.ok_push (B.ok_p v)

lemma size_pc (v) : size (B.pc s v) = wnorm B.w v :=
  (s.size_push _).trans (B.size_p v)

lemma dist_pc_le (v w) :
    dist (B.pc s v) (B.pc s w) ≤ wnorm B.w (v - w) :=
  (s.dist_push ..).trans (B.dist_p_le v w)

lemma pc_zero : B.pc s 0 = 0 := by
  rw [← size_eq_zero, size_pc, wnorm_zero]

lemma pc_smul {a : ℝ} (ha : 0 ≤ a) (v) :
    B.pc s (a • v) = dil a (B.pc s v) := by
  rw [pc, pc, B.p_smul ha, s.push_dil ha]

lemma le_D_pc {X : B.P.Swatch} (hX : 0 ≤ X) (v) :
    B.toStudio.D (B.p v) X ≤ s.D (B.pc s v) X :=
  s.le_D_push hX (B.ok_p v)

lemma lower_pc (b z v) :
    wdot B.w (B.r b z) v ≤ s.D (B.pc s v) (B.test b z) :=
  (B.lower b z v).trans (B.le_D_pc s (B.test_nonneg b z) v)

lemma lower_K_pc (v) :
    wdot B.w (av (base B.ι) (B.r false)) v +
      wdot B.w (av (base B.ι) (B.r true)) v ≤ s.D (B.pc s v) B.K :=
  (B.lower_K v).trans (B.le_D_pc s B.K_nonneg v)

@[fun_prop] lemma continuous_pc : Continuous (B.pc s) :=
  s.continuous_push.comp B.continuous_p

@[fun_prop] lemma slow_pc : Slow (B.pc s) :=
  s.slow_push B.slow_p

@[fun_prop] lemma continuous_defect {X : Type*} [TopologicalSpace X]
    {v w : X → B.Lane → ℝ} (hv : Continuous v) (hw : Continuous w) :
    Continuous fun x => B.defect s (v x) (w x) := by
  unfold defect; fun_prop

@[fun_prop] lemma slow_defect {X : Type*} [PseudoMetricSpace X]
    {v w : X → B.Lane → ℝ} (hv : Slow v) (hw : Slow w) :
    Slow fun x => B.defect s (v x) (w x) := by
  unfold defect; fun_prop

/-! ## Defect inequalities -/

lemma le_pair_pc (v w) :
    wdot B.w v w ≤ pair (B.pc s v) (B.pc s w) := by
  have h := pow_le_pow_left₀ dist_nonneg (B.dist_pc_le s v w) 2
  rw [dist_sq_eq, size_pc, size_pc] at h
  simp only [wnorm_sq B.w_nonneg, wdot_sub_left, wdot_sub_right, wdot_comm B.w w v] at h
  linarith only [h]

lemma defect_nonneg (v w) : 0 ≤ B.defect s v w :=
  sub_nonneg.mpr (B.le_pair_pc ..)

lemma defect_smul_left {a : ℝ} (ha : 0 ≤ a) (v w) :
    B.defect s (a • v) w = a * B.defect s v w := by
  rw [defect, defect, B.pc_smul s ha, pair_dil_left ha, wdot_smul_left, mul_sub]

lemma defect_smul_right {a : ℝ} (ha : 0 ≤ a) (v w) :
    B.defect s v (a • w) = a * B.defect s v w := by
  rw [defect_comm, B.defect_smul_left s ha, defect_comm]

lemma defect_zero_left (w) : B.defect s 0 w = 0 := by simp [defect, pc_zero]

lemma defect_zero_right (v) : B.defect s v 0 = 0 := by simp [defect, pc_zero]

lemma abs_defect_sub_left (u v w) :
    |B.defect s u w - B.defect s v w| ≤ 2 * wnorm B.w (u - v) * wnorm B.w w := by
  rw [defect, defect, sub_sub_sub_comm, ← wdot_sub_left, mul_assoc, two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ (abs_wdot_le B.w_nonneg ..))
  refine (abs_pair_sub_left ..).trans ?_
  rw [size_pc]
  exact mul_le_mul_of_nonneg_right (B.dist_pc_le ..) (wnorm_nonneg ..)

lemma abs_defect_sub_right (u v w) :
    |B.defect s u v - B.defect s u w| ≤ 2 * wnorm B.w u * wnorm B.w (v - w) := by
  rw [defect_comm, B.defect_comm s u, mul_right_comm]
  exact B.abs_defect_sub_left ..

lemma defect_le (v w) :
    B.defect s v w ≤ 2 * wnorm B.w v * wnorm B.w w := by
  simpa only [defect_zero_left, sub_zero] using (abs_le.mp (B.abs_defect_sub_left s v 0 w)).2

lemma dist_cadd_pc_sq (v w) :
    dist (cadd (B.pc s v) (B.pc s w)) (B.pc s (v + w)) ^ 2 ≤ 2 * B.defect s v w := by
  have h := (add_le_add (B.le_pair_pc s v (v+w)) (B.le_pair_pc s w (v+w))).trans
    (pair_cadd ..)
  rw [dist_sq_eq, size_sq_cadd, defect]
  simp only [size_pc, wnorm_sq B.w_nonneg, wdot_add_left, wdot_add_right,
    wdot_comm B.w w v] at h ⊢
  linarith only [h]

lemma pair_sum_pc_le (v w) (y : s.F) :
    pair (B.pc s v) y + pair (B.pc s w) y ≤
      pair (B.pc s (v + w)) y + √(2 * B.defect s v w) * size y := by
  refine (pair_cadd ..).trans (sub_le_iff_le_add'.mp ?_)
  exact (abs_le.mp (abs_pair_sub_left ..)).2.trans
    (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (B.dist_cadd_pc_sq ..)) (size_nonneg _))

/-! ## Statistics -/

lemma gain_nonneg : 0 ≤ B.gain s := by
  unfold gain
  exact av_nonneg fun _ => B.defect_nonneg ..

lemma gain_le : B.gain s ≤ 2 * B.energy := by
  rw [gain, energy, ← av_const_mul]
  refine av_mono (fun z => (B.defect_le ..).trans ?_)
  rw [wnorm_neg, sq, mul_assoc]

lemma res_pc_le (v) : s.res (B.pc s v) ≤ wnorm B.w v := by
  rw [← B.size_pc s]
  exact s.res_le_size _

lemma residue_nonneg : 0 ≤ B.residue s := by
  unfold residue
  exact av_nonneg fun _ => sq_nonneg _

lemma residue_le : B.residue s ≤ B.energy := by
  unfold residue energy
  exact av_mono fun _ => pow_le_pow_left₀ (s.res_nonneg _) (B.res_pc_le ..) _

variable {s} {t : B.State}

lemma gain_mono (r : Travel s t) : B.gain s ≤ B.gain t := by
  unfold gain
  exact av_mono fun _ => B.defect_mono r ..

lemma slope_mono (r : Travel s t) : B.slope s ≤ B.slope t :=
  r.size_G_mono B.K_nonneg

lemma res_pc_mono (r : Travel s t) (v) :
    t.res (B.pc t v) ≤ s.res (B.pc s v) := by
  rw [← B.move_pc r]
  exact r.res_move _

lemma residue_mono (r : Travel s t) : B.residue t ≤ B.residue s := by
  unfold residue
  exact av_mono fun _ => pow_le_pow_left₀ (t.res_nonneg _) (B.res_pc_mono r _) _

end OAI.NumberTheory.BSD.GFrame.Bench
