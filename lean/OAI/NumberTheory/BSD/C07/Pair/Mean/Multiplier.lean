module
public import OAI.NumberTheory.BSD.AG.Jet.MatDefs

/-!
# Uniform constant for cone fees

Depends only on the horizontal geometry `E` and packet constant `K`.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
namespace OAI.NumberTheory.BSD.C07

def meanMul (E : Geo) (K : ℝ) : ℝ :=
  1000 * (1 + max K 0 + max (AG.jetCost E) 0)

lemma meanMul_pos (E : Geo) (K : ℝ) : 0 < meanMul E K :=
  mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg zero_lt_one (le_max_right ..))
      (le_max_right ..))

lemma meanMul_mono (E : Geo) : Monotone (meanMul E) := by
  intro x y h
  unfold meanMul
  gcongr

end OAI.NumberTheory.BSD.C07
