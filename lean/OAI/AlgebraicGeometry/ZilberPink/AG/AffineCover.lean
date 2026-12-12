module

public import OAI.AlgebraicGeometry.ZilberPink.AG.AffineOpen

/-!
# Finite affine covers
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable (X : Type) [Var X]

lemma exists_affine_cover :
    ∃ (ι : Type) (_ : Finite ι) (u : ι → Set X) (_ : ∀ i, Fact (ZLC (u i))),
      (∀ i, ZO (u i)) ∧ (∀ i, IsAffine (model ↥(u i)).X) ∧ (⋃ i, u i) = univ := by
  choose u _ ho hx _ a using fun x : X => exists_affine_open
    (show univ ∈ znhds x from Filter.univ_mem)
  let := zar X
  obtain ⟨s,h⟩ := (isCompact_univ (X := X)).elim_finite_subcover u ho (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  exact ⟨s,inferInstance,fun i => u i,fun i => inferInstance,fun i => ho i,fun i => a i,
    eq_univ_of_forall (fun x => by
      obtain ⟨i,hi,m⟩ := mem_iUnion₂.mp (h (mem_univ x))
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,m⟩)⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
