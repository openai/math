module

import Mathlib.Data.Int.LeastGreatest

public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.AG.OpDetectAPI.Detection
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
import OAI.NumberTheory.Langlands.AG.Rep

/-! # Dimension via duality -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [CycleAPI k] [OpDetectAPI k]
    {X : Space k} [Good X] {x : CH X} {d : ℤ}

lemma Duality.dim_eq (h : Duality x d) (hne : Nonempty X.Pt) : dim X = dimBound d := by
  obtain ⟨b,hb⟩ := exists_dim_le_nat (CycleAPI.dim_finite X)
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := Int.exists_greatest_of_bdd (P := fun i => i ∈ Set.range (@iDim _ _ X))
    (show ∃ b, _ from ⟨b,by
      rintro _ ⟨t,rfl⟩
      exact (dim_le_nat (CycleAPI.dim_finite X) b).mp hb (Set.mem_univ t)⟩) (Set.range_nonempty _)
  have top : Set.univ ⊆ dimLE X (iDim t) := fun y _ => ht _ ⟨y,rfl⟩
  have hn : cl X t ≠ 0 := by
    intro e
    exact Cy.gen_ne_zero t
      (Cy.classMap_inj top (Cy.gen_mem_graded.mpr rfl) (Submodule.zero_mem _)
        (by rwa [Cy.classMap_gen,map_zero]))
  let α := Op.fromClass x (𝟙 X) (cl X t)
  have ha : α.eval x ≠ 0 := by rwa [h.fromClass_eval]
  have le : iDim t ≤ d := by
    by_contra! ht
    have hz : α = 0 := OpDetectAPI.neg (h.fromClass_degree _ (cl_grade t))
      (sub_neg.mpr ht)
    exact ha (by rw [hz]; exact map_zero (Op.onClass x _))
  have ge : d ≤ iDim t := by
    by_contra! ht
    have hz := h.degree
    rw [grade_eq_bot (fun y => ((top (Set.mem_univ y)).trans_lt ht).ne), Submodule.mem_bot] at hz
    exact ha (by rw [hz,map_zero])
  rw [← le.antisymm ge]
  have hd (y : X.Pt) : dimBound (iDim y) = dimCl y := by
    rw [iDim,dimBound_natCast,← WithBot.coe_natCast,
      ENat.natCast_toNat (dimCl_ne_top_of_dim (CycleAPI.dim_finite X) y)]
  exact le_antisymm (dim_le_iff.mpr fun y => (hd y).ge.trans (dimBound_mono (ht _ ⟨_,rfl⟩)))
    ((hd t).le.trans (dimCl_le_dim t))

lemma Duality.dimLE (h : Duality x d) : DimLE X d :=
  dim_le_iff.mpr fun t => (dimCl_le_dim t).trans (h.dim_eq ⟨t⟩).le

variable [Good (Space.pt k)] [ChowPointAPI k]
  {α : Op X.toPt}

lemma Op.Strong.dim_eq (h : α.Strong d) (hne : Nonempty X.Pt) :
    dim X = dimBound (-d) := by
  simpa only [zero_sub] using ((pt_duality k).strong h).dim_eq hne

lemma Op.Strong.dimLE (h : α.Strong d) : DimLE X (-d) :=
  dim_le_iff.mpr fun t => (dimCl_le_dim t).trans (h.dim_eq ⟨t⟩).le

end OAI.NumberTheory.Langlands.AG
