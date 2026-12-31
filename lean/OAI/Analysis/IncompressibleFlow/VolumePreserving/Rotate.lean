module

public import OAI.Analysis.IncompressibleFlow.AmbientExtension.Ambient.Extend
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
public import OAI.Analysis.VectorCalculus.ScopedInstances
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Bounds

/-! # Compactly extended rotations -/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

public section

open Set Metric

namespace VolumePreserving.Motion

open scoped FastVector

/-- Rotation in unit-size support, exact on a smaller ball. -/
theorem rotate_small {r : ℝ} (hr : r < 1) :
    ∃ C ≥ 1, ∀ (O : R3 ≃ₗᵢ[ℝ] R3), O.toLinearMap.det = 1 →
      ∃ F : Motion, F.IsMove ∧ F.SupportedIn (ball 0 1) ∧ F.Bound C ∧
        EqOn (F 1) O (closedBall 0 r) := by
  -- Use a compact set of rotation matrices as extension parameters.
  let A := closedBall (0 : R3 →L[ℝ] R3) 1 ∩ {P | P.det = 1}
  have hA : IsCompact A :=
    (isCompact_closedBall ..).inter_right
      (isClosed_eq ContinuousLinearMap.continuous_det continuous_const)
  have hK := isCompact_closedBall (0 : R3) r
  refine (Ambient.extend_family_convex
    (F := fun P : R3 →L[ℝ] R3 => P) hA hK (convex_closedBall ..) isOpen_ball
    (convex_ball ..).isPreconnected (closedBall_subset_ball hr)
    (fun _ _ => gevreyAt_fst.clm_apply gevreyAt_snd) ?_ ?_ ?_).elim ?main
  case main =>
    rintro S ⟨-, hs, C, hC, h⟩
    refine ⟨C, hC, fun O det => ?_⟩
    let P := O.toLinearIsometry.toContinuousLinearMap
    have bn : ‖P‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
    obtain ⟨F, m, -, s, b, e⟩ := h P ⟨mem_closedBall_zero_iff.mpr bn, det⟩
    exact ⟨F, m, s.mono hs, b, fun _ hx => e.self_of_nhdsSet hx⟩
  · intro P hP
    have det : P.det ≠ 0 := (show P.det = 1 from hP.2).symm ▸ one_ne_zero
    exact (P.toLinearMap.equivOfDetNeZero det).injective.injOn
  · intro P hP x hx
    apply closedBall_subset_ball hr
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact (P.le_opNorm x).trans ((mul_le_of_le_one_left (norm_nonneg x)
      (mem_closedBall_zero_iff.mp hP.1)).trans hx)
  · exact .of_forall fun x P hP => by rw [P.fderiv]; exact hP.2

/-- Uniform compact motions implementing rotations on balls by
dilating the unit-scale ambient extension family. -/
theorem rotate :
    ∃ C ≥ 1, ∀ {r : ℝ}, 1 ≤ r →
      ∀ (O : R3 ≃ₗᵢ[ℝ] R3), O.toLinearMap.det = 1 →
      ∃ F : Motion, F.IsMove ∧ F.SupportedIn (ball 0 r) ∧ F.Bound (C * r) ∧
        EqOn (F 1) O (closedBall 0 (r / 2)) := by
  obtain ⟨C, hC, h⟩ := rotate_small (show (1 : ℝ) / 2 < 1 by norm_num)
  refine ⟨C, hC, fun {r} hr O det => ?_⟩
  have hp := zero_lt_one.trans_le hr
  obtain ⟨F, m, s, b, e⟩ := h O det
  refine ⟨F.dilate r, m.dilate _, ?_, b.dilate hr hp.ne' (abs_of_pos hp).le ?_, ?_⟩
  · simpa only [mul_one] using s.dilate_ball hp
  · rw [abs_of_pos (inv_pos.mpr hp)]; exact (inv_le_one_of_one_le₀ hr).trans hr
  · intro x hx
    have hx' : r⁻¹ • x ∈ closedBall 0 (1 / 2) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le,
        inv_mul_le_iff₀ hp, ← mul_div_assoc, mul_one]
      exact mem_closedBall_zero_iff.mp hx
    rw [F.dilate_apply hp.ne', e hx', map_smul, smul_inv_smul₀ hp.ne']

end VolumePreserving.Motion

end

end OAI.Analysis.IncompressibleFlow
