module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import Mathlib.Analysis.Calculus.MeanValue

/-! A size in leaf units, bounding thickness and derivative.
It is deliberately measured in unbalanced coordinates to avoid
additional exponential losses for edges far to one side.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam

/-- Joint sup norm through first order in forward (leaf) units. -/
def skin (p : Seam) : ℝ := P1.decayNorm 0 1 p.rawFibers

variable (p : Seam)

lemma skin_nonneg : 0 ≤ p.skin := P1.decayNorm_nonneg ..

private lemma raw : P1.HasDecay 0 p.rawFibers := by
  simpa only [sub_self] using! (p.smooth.hasDecay le_rfl).rawFibers

lemma skin_le : p.skin ≤ 3 * p.decayNorm (1/2) 1 := by
  simpa only [sub_self, pow_one] using! (p.smooth.hasDecay le_rfl).norm_rawFibers 1

lemma abs_le_skin (z) : |p z| ≤ p.skin := by
  simpa [skin] using! p.raw.le_norm (k := 1) (Nat.zero_le 1) z.g z.t

lemma abs_deriv_le_skin (g t) : |deriv (fun x => p ⟨x,g⟩) t| ≤ p.skin := by
  simpa [skin] using! p.raw.le_norm (le_refl 1) g t

lemma skin_lip (g x y) : |p ⟨x,g⟩ - p ⟨y,g⟩| ≤ p.skin * |x-y| :=
  (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := fun x => p ⟨x,g⟩)
    (fun x _ => (p.smooth.contDiff g).differentiable (by simp) x)
    (fun t _ => p.abs_deriv_le_skin g t)
    (Set.mem_univ y) (Set.mem_univ x)

lemma skin_smul {z : ℝ} (hz : 0 < z) : (z • p).skin = z * p.skin := by
  have h {z : ℝ} (hz : 0 < z) (p : Seam) : (z • p).skin ≤ z * p.skin := by
    simpa only [Real.norm_of_nonneg hz.le] using! p.raw.norm_const_smul z 1
  refine le_antisymm (h hz _) ?_
  rw [← le_inv_mul_iff₀ hz]
  simpa only [inv_smul_smul₀ hz.ne'] using h (inv_pos.mpr hz) (z • p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
