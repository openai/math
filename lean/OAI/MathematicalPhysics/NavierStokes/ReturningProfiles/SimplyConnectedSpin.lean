module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.QuaternionRotation
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Simple connectivity of the spin group

For winding numbers (§17). Fill a loop linearly off-sphere; avoid zero by
smooth approximation and dimension, then renormalize.
-/

open scoped OAI.Analysis.NormEstimates

public section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped unitInterval Quaternion Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
open Set

private theorem fill_aux (f : ℝ × ℝ → ℍ) (hf : UniformContinuous f) :
    ∃ h : C(ℝ × ℝ, Rotor), ∀ x, ‖f x‖ = 1 → (h x).1 = f x := by
  have pos : 0 < (1 / 4 : ℝ) := by norm_num
  obtain ⟨g, gd, near⟩ := hf.exists_contDiff_dist_le pos
  have rank : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ ℍ := by
    rw [Module.finrank_prod, Rotor.quat_dim]
    simp
  obtain ⟨d, hd, small⟩ :=
    ((gd.differentiable (by simp)).dense_compl_range_of_finrank_lt_finrank rank).exists_dist_lt 0 pos
  rw [dist_zero_left] at small
  let weight x := min 1 (2 * max 0 (1 - ‖f x‖))
  let h x := f x + weight x • (g x - f x - d)
  have cont : Continuous h := by
    have := hf.continuous
    have := gd.continuous
    unfold h weight; fun_prop
  have nz (x) : h x ≠ 0 := by
    by_cases hx : ‖f x‖ ≤ 1 / 2
    · have hw : weight x = 1 :=
        min_eq_left (by linarith [le_max_right 0 (1 - ‖f x‖)])
      intro hy
      exact hd ⟨x, by unfold h at hy; rw [hw, one_smul] at hy; linear_combination (norm := abel) hy⟩
    · have hw : 0 ≤ weight x := by unfold weight; positivity
      intro hy
      apply hx
      calc
        ‖f x‖ = ‖weight x • (g x - f x - d)‖ :=
          (congrArg norm (eq_neg_of_add_eq_zero_left hy)).trans (norm_neg _)
        _ ≤ ‖g x - f x - d‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
          exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left ..)
        _ ≤ 1 / 2 := (norm_sub_le ..).trans (by
          rw [← dist_eq_norm]; linarith [near x])
  refine ⟨⟨fun x => ⟨‖h x‖⁻¹ • h x, by simp [norm_smul, nz x]⟩, by
    apply Continuous.subtype_mk
    exact (cont.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz x))).smul cont⟩, ?_⟩
  intro x hx
  simp [h, weight, hx]

private theorem fill (f : I × I → ℍ) (hf : Continuous f) :
    ∃ h : C(I × I, Rotor), ∀ x (y : Rotor), f x = y.val → h x = y := by
  let clip := projIcc (0 : ℝ) 1 zero_le_one
  have c : UniformContinuous clip := (LipschitzWith.projIcc _).uniformContinuous
  obtain ⟨h, hh⟩ := fill_aux _
    ((CompactSpace.uniformContinuous_of_continuous hf).comp (c.prodMap c))
  refine ⟨h.comp ⟨Prod.map Subtype.val Subtype.val, by fun_prop⟩, ?_⟩
  rintro ⟨x, y⟩ z e
  have := hh (x, y)
  simp [clip, e] at this
  exact Subtype.ext this

instance : SimplyConnectedSpace Rotor := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, ?_⟩
  intro q p
  obtain ⟨h, hh⟩ := fill (fun x => (p x.2).1 + x.1.val • (q.1 - (p x.2).1)) (by fun_prop)
  refine ⟨{ toContinuousMap := h
            map_zero_left := fun t => hh _ _ (by simp)
            map_one_left := fun t => hh _ _ (by simp)
            prop' := ?_ }⟩
  rintro s t (ht | ht)
  · exact hh _ _ (by simp [ht])
  · have : t = 1 := ht
    exact hh _ _ (by simp [this])

namespace SO3

lemma fundamental_card (Q : SO3) : Nat.card (FundamentalGroup SO3 Q) = 2 := by
  obtain ⟨r, hr⟩ := onto Q
  exact (Nat.card_congr ((quotientCover.fundamentalGroupEquiv ⟨r, hr⟩).toEquiv.trans
    MulOpposite.opEquiv.symm)).trans ker_card

instance (Q : SO3) : Finite (FundamentalGroup SO3 Q) :=
  Nat.finite_of_card_ne_zero (by rw [fundamental_card]; decide)

end SO3
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
