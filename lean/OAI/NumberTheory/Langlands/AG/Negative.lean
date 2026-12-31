module

public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.ChowCut
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.Fibers

/-! # No negative operations for a finite map -/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space Cy

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [CycleAPI k]
  {X Y : Space k} {f : Y ⟶ X} {α : Op f} {i : ℤ}

private lemma aux [Good X] [Good Y] (h : α.HasDegree i) (hi : i < 0)
    (hd : ∀ y, iDim y ≤ iDim (ptMap f y)) (x : CH X) :
    α.eval x = 0 := by
  obtain ⟨z,rfl⟩ := classMap_surjective _ x
  rw [← classMap_cut]
  suffices cut α z = 0 by rw [this,map_zero]
  induction z using Cy.inductionOn with
  | gen x =>
    ext y
    by_contra hy
    replace hy := Finsupp.mem_support_iff.mpr hy
    have h₁ := mem_graded.mp (cut_graded h (gen_mem_graded.mpr rfl)) y hy
    have h₂ := carrier_cut α (gen x) (supported_carrier _ hy)
    rw [carrier_gen] at h₂
    have h₃ := (hd y).trans (dimLE_closurePt (CycleAPI.dim_finite X) x h₂)
    omega
  | _ => simp only [map_zero,map_add,map_smul, *,add_zero,smul_zero]

public lemma Op.neg_finite [ChowModelAPI k]
    (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (hf : FiniteMap f) (hr : BRep f) (h : α.HasDegree i) (hi : i < 0) : α = 0 := by
  let := ZeroCast.charP k p
  apply Op.ext_perf p
  intro T U ht u v g s x
  have := hr s
  rw [← base_eval, zero_act]
  refine aux (h.base s) hi (fun y => ?_) x
  exact (iDim_eq_of_dimCl ((FiniteMap.base hf s).integralMap.dimCl_eq
    (ht.perfection p).locallyFiniteExpansion y)).ge

end OAI.NumberTheory.Langlands.AG
