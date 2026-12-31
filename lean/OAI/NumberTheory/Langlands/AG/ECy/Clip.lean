module

public import OAI.NumberTheory.Langlands.AG.TopAPI

/-!
# Selecting coefficients of a top-degree étale cycle
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace ECy

variable {k : Type} [Field k] [BM (Space k)] [ChartChow k]
  {X : Space k} {n : ℤ}

open scoped Classical

/-- Clip by an arbitrary set of points, keeping the top coefficients over it.
No closure requirement on the set. -/
def clip (s : Set X.Pt) (z : ECy X n) : ECy X n :=
  Classical.epsilon (fun y => ∀ x, HasDim x n →
    coeff x y = if x ∈ s then coeff x z else 0)

lemma coeff_clip [Biv (Space k)] [ECyAPI k] (hx : Charted X) (hxd : DimLE X n)
    (s : Set X.Pt) (z : ECy X n) (x) (hd : HasDim x n) :
    coeff x (clip s z) = if x ∈ s then coeff x z else 0 :=
  Classical.epsilon_spec (exists_coeff hx hxd (fun x => if x ∈ s then coeff x z else 0)) x hd

end ECy
end OAI.NumberTheory.Langlands.AG
