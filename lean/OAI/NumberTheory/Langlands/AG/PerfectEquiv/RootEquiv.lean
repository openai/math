module

public import OAI.NumberTheory.Langlands.AG.Equiv

/-! # Relative Frobenius is a perfect equivalence -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.PerfectEquiv

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma root_proj (X : Space k) : PerfectEquiv p (X.rootProjHom p) := by
  intro A _
  change Function.Bijective (X.map (rootProj p A))
  refine Function.bijective_iff_has_inverse.mpr ⟨X.map (inv (rootProj p A)), ?_, ?_⟩
  · intro x
    rw [← X.map_comp, IsIso.hom_inv_id, X.map_id]
  · intro x
    rw [← X.map_comp, IsIso.inv_hom_id, X.map_id]

lemma root_step (X : Space k) (n : ℕ) : PerfectEquiv p (X.rootStep p n) :=
  root_proj p _

lemma root_proj_n (X : Space k) (n : ℕ) : PerfectEquiv p (Space.perfection.π p X n) := by
  induction n with
  | zero => exact PerfectEquiv.proj p X
  | succ n ih =>
    exact PerfectEquiv.of_comp_right
      ((Space.perfection.π_step p (X := X) n).symm ▸ ih) (root_step p X n)

end OAI.NumberTheory.Langlands.AG.PerfectEquiv
