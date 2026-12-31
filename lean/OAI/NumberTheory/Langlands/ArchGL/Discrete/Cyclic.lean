module

public import OAI.NumberTheory.Langlands.ArchGL.Discrete.Mirabolic
public import OAI.NumberTheory.Langlands.ArchGL.Two
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Cyclicity of the coherent vectors
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Discrete

open Two Complex MeasureTheory
open scoped InnerProductSpace

variable (k : ℕ) (a : ℝˣ) (b : ℝ) (g : G)

lemma wave_mir (x : ℝ) :
    wave k (upper b * torus a * g) x = factor a b x * wave k g ((a : ℝ)*x) := by
  have hd : D (upper b * torus a * g) = D g * a := by
    simp [D, mul_comm]
  have he : den (upper b * torus a * g) = den g := by
    simp [den, Matrix.mul_apply, Fin.sum_univ_two]
  have hz : z (upper b * torus a * g) = (a : ℝ) * z g - I*b := by
    rw [z, z, he, ← mul_div_assoc, div_sub' (den_ne g)]
    congr 1
    simp [num, den, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (b * (g 1 0 : ℂ)) * I_sq
  rw [wave, wave, hd, mul_assoc]
  split
  · rw [he, hz, abs_mul, Real.sqrt_mul (abs_nonneg _), factor,
      ofReal_mul, ofReal_mul, neg_sub, sub_mul, exp_sub, neg_mul, exp_neg]
    rw [mul_left_comm (z g), ← mul_assoc _ (z g)]
    ring
  · rw [mul_zero]

lemma mir_e :
    mir a b (e k g) = e k (upper b * torus a * g) := by
  apply Lp.ext
  filter_upwards [coe_mir a b (e k g), coe_e k (upper b * torus a * g),
    (Measure.quasiMeasurePreserving_smul volume a.ne_zero).ae (coe_e k g)] with x hm he hg
  rw [smul_eq_mul] at hg
  rw [hm, he, hg, wave_mir]

lemma e_ne_zero : e k g ≠ 0 := by
  intro h
  have := inner_e k g g
  rw [h, inner_zero_left, inv_mul_cancel, discreteCoeff_one, mul_one] at this
  exact (gramNorm_pos k).ne (by exact_mod_cast this)

/-- Testing against all coherent vectors determines a vector. -/
lemma ext_e (f f' : H) (h : ∀ g, ⟪e k g, f⟫_ℂ = ⟪e k g, f'⟫_ℂ) : f = f' := by
  apply sub_eq_zero.mp
  apply zero_of_orthog (e_ne_zero k 1)
  intro a b
  rw [mir_e, inner_eq_zero_symm, inner_sub_right, h, sub_self]

lemma dense_e :
    Dense (Submodule.span ℂ (Set.range (e k)) : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr fun f hf => ?_
  rw [Submodule.mem_bot]
  refine ext_e k f 0 fun g => ?_
  rw [inner_zero_right]
  exact hf _ (Submodule.subset_span (Set.mem_range_self _))

end OAI.NumberTheory.Langlands.ArchGL.Discrete
