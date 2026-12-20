module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Smooth
public import OAI.NumberTheory.BSD.RADCOM.HMat.LDLDet
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Derivatives of inverse and determinant; local Lipschitz bound
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

open Filter
open scoped Topology ContDiff InnerProductSpace

variable {ι : Type} [Finite ι] {n : WithTop ℕ∞}

namespace QMat

theorem hasFDerivAt_inv {X : QMat ι ι} (h : IsUnit X) :
    HasFDerivAt Inv.inv (-ContinuousLinearMap.mulLeftRight ℝ _ X⁻¹ X⁻¹) X := by
  have h' := hasFDerivAt_ringInverse (𝕜 := ℝ) h.unit
  rw [← Ring.inverse_unit] at h'
  exact h'

theorem _root_.HasDerivAt.qmat_inv {f : ℝ → QMat ι ι} {f' : QMat ι ι} {x : ℝ}
    (hf : HasDerivAt f f' x) (h : IsUnit (f x)) :
    HasDerivAt (fun y => (f y)⁻¹) (-((f x)⁻¹ * f' * (f x)⁻¹)) x :=
  (hasFDerivAt_inv h).comp_hasDerivAt x hf

private theorem smooth_col_det : ContDiff ℝ n (fun X : QMat ι ι => X.colMap.det) := by
  let b := Module.finBasis ℝ (QCol ι)
  conv => arg 3; ext X; rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  simp only [LinearMap.toMatrix_apply, colMap_apply]
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.comp
    (contDiff_mul.comp (contDiff_id.prodMk contDiff_const))

@[fun_prop] theorem contDiffAt_gdet {X : QMat ι ι} (h : IsUnit X) :
    ContDiffAt ℝ n gdet X := by
  have h' := gdet_pos.mpr h
  unfold gdet at h' ⊢
  rw [Real.sqrt_pos, Real.sqrt_pos, abs_pos] at h'
  have habs : ContDiffAt ℝ n (fun X => |X.colMap.det|) X := by
    simpa only [Real.sqrt_sq_eq_abs] using
      ((smooth_col_det (n := n)).contDiffAt.pow 2).sqrt (pow_ne_zero 2 h')
  exact (habs.sqrt (abs_ne_zero.mpr h')).sqrt
    (Real.sqrt_pos.mpr (abs_pos.mpr h')).ne'

end QMat

namespace HMat

variable {A : HMat ι}

theorem hasFDerivAt_inv (h : IsUnit A.mat) :
    HasFDerivAt Inv.inv (-pullL A⁻¹.mat) A := by
  have H := QMat.hermL.hasFDerivAt.comp A
    ((QMat.hasFDerivAt_inv h).comp A matL.hasFDerivAt)
  refine (H.congr_of_eventuallyEq (f₁ := Inv.inv) ?_).congr_fderiv ?_
  · exact Eventually.of_forall fun B => (herm_mat B⁻¹).symm
  ext1 B
  change (-((A⁻¹.mat) * B.mat * A⁻¹.mat)).herm = -B.pull A⁻¹.mat
  rw [← herm_mat (-B.pull _), mat_neg, mat_pull, adj_mat]

theorem _root_.HasDerivAt.hmat_inv {f : ℝ → HMat ι} {f' : HMat ι} {x : ℝ}
    (hf : HasDerivAt f f' x) (h : IsUnit (f x).mat) :
    HasDerivAt (fun y => (f y)⁻¹) (-f'.pull (f x)⁻¹.mat) x :=
  (hasFDerivAt_inv h).comp_hasDerivAt x hf

@[fun_prop] theorem contDiffAt_det (h : IsUnit A.mat) : ContDiffAt ℝ n det A :=
  (QMat.contDiffAt_gdet h).comp A contDiff_mat.contDiffAt

private theorem fderiv_det_cov (h : IsUnit A.mat) (x : QCol ι) :
    fderiv ℝ det A x.cov = A.det * A⁻¹.quad x := by
  have hf := ((contDiffAt_det (n := 1) h).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => A + t • x.cov) x.cov 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const x.cov).const_add A
  have h1 : HasDerivAt (fun t : ℝ => (A + t • x.cov).det) (fderiv ℝ det A x.cov) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := det) (l' := fderiv ℝ det A) 0 (by simpa using hf) hline
  have h2 : HasDerivAt (fun t : ℝ => A.det * (1 + t * A⁻¹.quad x)) (A.det * A⁻¹.quad x) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (A⁻¹.quad x)).const_add 1).const_mul A.det
  apply h1.unique (h2.congr_of_eventuallyEq ?_)
  have : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1 + t * A⁻¹.quad x :=
    (show ContinuousAt (fun t => 1 + t * A⁻¹.quad x) (0:ℝ) from by fun_prop).eventually
      (eventually_gt_nhds (by simp))
  filter_upwards [this] with t ht
  rw [det_update h, abs_of_pos ht]

theorem cov_ext_CLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : HMat ι →L[ℝ] E} (h : ∀ x : QCol ι, f x.cov = g x.cov) : f = g := by
  have hpos (B : HMat ι) (hB : 0 ≤ B) : f B = g B :=
    nonneg_cov_induction (fun B => f B = g B) (by simp)
      (fun _ _ hi x => by rw [map_add, map_add, hi, h x]) hB
  ext1 B
  rw [← sub_sub_cancel (‖B‖ • 1) B, map_sub, map_sub g]
  exact congrArg₂ (· - ·) (hpos _ (smul_nonneg (norm_nonneg B) zero_le_one))
    (hpos _ (sub_nonneg.mpr B.le_norm_smul_one))

theorem hasFDerivAt_det (h : IsUnit A.mat) :
    HasFDerivAt det (A.det • innerSL ℝ A⁻¹) A := by
  refine ((contDiffAt_det (n := 1) h).differentiableAt (by simp)).hasFDerivAt.congr_fderiv ?_
  refine cov_ext_CLM fun x => ?_
  rw [fderiv_det_cov h, ← inner_cov]
  rfl

theorem _root_.HasDerivAt.hmat_det {f : ℝ → HMat ι} {f' : HMat ι} {x : ℝ}
    (hf : HasDerivAt f f' x) (h : IsUnit (f x).mat) :
    HasDerivAt (fun y => (f y).det) ((f x).det * ⟪(f x)⁻¹, f'⟫_ℝ) x :=
  (hasFDerivAt_det h).comp_hasDerivAt x hf

@[fun_prop] theorem PosDef.contDiffAt_detP (h : A.PosDef) : ContDiffAt ℝ n detP A :=
  (contDiffAt_det h.isUnit).congr_of_eventuallyEq (h.eventually.mono (fun _ p => p.detP_eq))

theorem PosDef.hasFDerivAt_detP (h : A.PosDef) :
    HasFDerivAt detP (A.detP • innerSL ℝ A⁻¹) A := by
  rw [h.detP_eq]
  exact (hasFDerivAt_det h.isUnit).congr_of_eventuallyEq
    (h.eventually.mono (fun _ p => p.detP_eq))

theorem _root_.HasDerivAt.hmat_detP {f : ℝ → HMat ι} {f' : HMat ι} {x : ℝ}
    (hf : HasDerivAt f f' x) (h : (f x).PosDef) :
    HasDerivAt (fun y => (f y).detP) ((f x).detP * ⟪(f x)⁻¹, f'⟫_ℝ) x :=
  h.hasFDerivAt_detP.comp_hasDerivAt x hf

theorem detP_sub_cov_le (A : HMat ι) (x : QCol ι) {t : ℝ} (ht : 0 ≤ t) :
    A.detP - (A - t • x.cov).detP ≤ (A + x.cov).detP * t := by
  by_cases h : A.PosDef
  · rw [sub_eq_add_neg A, ← neg_smul, detP_update h,
      show (A + x.cov).detP = (A + (1:ℝ) • x.cov).detP by rw [one_smul],
      detP_update h]
    calc
      _ ≤ A.detP - A.detP * (1 + -t * A⁻¹.quad x) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left ..) A.detP_nonneg) _
      _ = A.detP * A⁻¹.quad x * t := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ A.detP_nonneg) ht
        exact le_max_of_le_left (by linarith)
  · rw [detP_eq_zero.mpr h]
    exact (sub_nonpos.mpr (detP_nonneg _)).trans (mul_nonneg (detP_nonneg _) ht)

private theorem detP_sub_sum_cov_le (A : HMat ι) (x : ι → QCol ι)
    (s : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    A.detP - (A - t • ∑ i ∈ s, (x i).cov).detP ≤
      s.card * ((A + ∑ i ∈ s, (x i).cov).detP * t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let S := ∑ i ∈ s, (x i).cov
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => (x i).cov_nonneg
    rw [Finset.sum_insert hi, add_comm (x i).cov, smul_add, ← sub_sub,
      Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      ← sub_add_sub_cancel A.detP (A - t • S).detP]
    refine add_le_add (ih.trans ?_) ((detP_sub_cov_le _ _ ht).trans ?_)
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (detP_mono ?_) ht)
        (Nat.cast_nonneg _)
      rw [← add_assoc]
      exact le_add_of_nonneg_right (x i).cov_nonneg
    · refine mul_le_mul_of_nonneg_right (detP_mono ?_) ht
      rw [← add_assoc]
      exact add_le_add ((sub_le_self A (smul_nonneg ht hS)).trans
        (le_add_of_nonneg_right hS)) le_rfl

theorem detP_sub_le (A B : HMat ι) :
    A.detP - B.detP ≤ Nat.card ι * (A + 1).detP * ‖A - B‖ := by
  let := Fintype.ofFinite ι
  obtain ⟨x, hx⟩ := exists_sum_cov_fintype (show 0 ≤ (1 : HMat ι) from zero_le_one)
  have H := detP_sub_sum_cov_le A x Finset.univ (norm_nonneg (A - B))
  rw [hx, Finset.card_univ, ← Nat.card_eq_fintype_card, ← mul_assoc] at H
  refine le_trans (sub_le_sub_left (detP_mono ?_) _) H
  exact sub_le_comm.mpr (A - B).le_norm_smul_one

theorem lipschitzOnWith_detP (C : HMat ι) :
    LipschitzOnWith ⟨Nat.card ι * (C + 1).detP,
      mul_nonneg (Nat.cast_nonneg _) (detP_nonneg _)⟩ detP (Set.Iic C) := by
  have h (A B : HMat ι) (h : A ≤ C) :
      A.detP - B.detP ≤ Nat.card ι * (C + 1).detP * dist A B := by
    rw [dist_eq_norm]
    exact (detP_sub_le A B).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (detP_mono (add_le_add h le_rfl)) (Nat.cast_nonneg _)) (norm_nonneg _))
  apply LipschitzOnWith.of_dist_le_mul
  intro A hA B hB
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨h A B hA, by rw [dist_comm]; exact h B A hB⟩

theorem locallyLipschitz_detP : LocallyLipschitz (detP (ι := ι)) := by
  intro A
  refine ⟨_, _, ?_, lipschitzOnWith_detP (A + 1)⟩
  apply Metric.mem_nhds_iff.mpr
  refine ⟨1, zero_lt_one, fun B hB => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hB
  change B ≤ A + 1
  rw [add_comm, ← sub_le_iff_le_add]
  exact (B - A).le_norm_smul_one.trans (smul_le_of_le_one_left zero_le_one hB.le)

end HMat
end OAI.NumberTheory.BSD.RADCOM
