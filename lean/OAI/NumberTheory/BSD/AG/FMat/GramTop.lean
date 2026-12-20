module

public import OAI.NumberTheory.BSD.AG.FMat.Gram
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Continuity of Gram evaluation

For the BSD rank proof.
-/

public section
namespace OAI.NumberTheory.BSD

variable {ι V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma continuous_dotV (x : ι →₀ ℂ) : Continuous (fun v : ι → V => dotV v x) := by
  simp_rw [dotV_eq_sum _ (Finset.Subset.refl x.support)]
  exact continuous_finsetSum _ (fun i _ => continuous_const.smul (continuous_apply i))

lemma continuous_gram (A : FMat ι ι ℂ) : Continuous (fun v : ι → V => gram v A) := by
  obtain ⟨s, hA⟩ := A.exists_in
  simp_rw [gram_eq_sum _ hA]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_apply i).inner (continuous_apply j))

end OAI.NumberTheory.BSD
