module

public import OAI.NumberTheory.Langlands.AG.Duality
public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
import OAI.NumberTheory.Langlands.AG.ChowSquare

/-!
# Duality bounds dimension

Every point germ must be reachable by cutting the stated duality
class, with support as small as its closure.
-/

public section
namespace OAI.NumberTheory.Langlands.AG.Duality

open _root_.CategoryTheory Space Cy

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [CycleAPI k]
  {X : Space k} [Good X] {x : CH X}

lemma iDim_bound {d : ℤ} (h : Duality x d) (y : X.Pt) : iDim y ≤ d := by
  obtain ⟨z,hz,rfl⟩ := classMap_surj h.degree
  obtain ⟨α,hα,e⟩ := h.graded_surj (locus.incl _) (CycleAPI.germ_grade y)
  by_contra hy
  have a : cut α z ∈ graded _ (iDim y) := by
    simpa using cut_graded e hz
  have zero : cut α z = 0 := by
    ext t
    by_contra ht
    have m := Finsupp.mem_support_iff.mpr ht
    have dt := mem_graded.mp a t m
    have b := carrier_dimLE (CycleAPI.dim_finite X) hz (carrier_cut α z (supported_carrier _ m))
    rw [mem_dimLE,(locus.proper isClosed_closure).iDim,dt] at b
    exact hy b
  rw [← classMap_cut,zero,map_zero] at hα
  exact germ_ne_zero y hα.symm

lemma bound_nat {d : ℕ} (h : Duality x d) : DimLE X d :=
  (dim_le_nat (CycleAPI.dim_finite X) d).mpr (fun y _ => h.iDim_bound y)

end OAI.NumberTheory.Langlands.AG.Duality
