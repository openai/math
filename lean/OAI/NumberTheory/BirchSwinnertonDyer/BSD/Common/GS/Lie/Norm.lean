module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# A norm for Lie algebras

Use a noncanonical norm to have easy access to calculus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie


variable (K E : Type) [NormedField K] [AddCommGroup E] [Module K E]

lemma exists_norm : ∃ _ : Norm E, NormedSpace.Core K E := by
  let b := Module.Free.chooseBasis K E
  let q (x : E) := ⨆ i, ‖b.repr x i‖₊
  have h x i : ‖b.repr x i‖₊ ≤ q x := by
    refine le_ciSup (f := fun i => ‖b.repr x i‖₊) ?_ i
    change BddAbove (Set.range (nnnorm ∘ (b.repr x)))
    rw [Set.range_comp]
    exact ((b.repr x).finite_range.image _).bddAbove
  let : Norm E := ⟨fun x => q x⟩
  refine ⟨this, ?_⟩
  exact
    { norm_nonneg := fun x => (q x).coe_nonneg
      norm_smul := fun c x => by
        change (q (c • x) : ℝ) = (↑(‖c‖₊ * q x) : ℝ)
        simp only [q, map_smul, Finsupp.smul_apply, nnnorm_smul, NNReal.mul_iSup]
      norm_triangle := fun x y => by
        change (q (x+y) : ℝ) ≤ ↑(q x + q y)
        rw [NNReal.coe_le_coe]
        apply ciSup_le'
        intro i
        rw [map_add, Finsupp.add_apply]
        exact (nnnorm_add_le _ _).trans (add_le_add (h _ _) (h _ _))
      norm_eq_zero_iff := fun x => by
        change (q x : ℝ) = 0 ↔ _
        rw [NNReal.coe_eq_zero]
        constructor
        · intro hx
          apply b.repr.injective; ext i
          simpa using (h x i).trans_eq hx
        · rintro rfl
          apply le_antisymm _ bot_le
          exact ciSup_le' (fun i => by simp) }

variable {K} (G : GS K)

instance : Norm G.Lie := (exists_norm K G.Lie).choose

lemma norm_core : NormedSpace.Core K G.Lie := (exists_norm K G.Lie).choose_spec

instance : NormedAddCommGroup G.Lie := NormedAddCommGroup.ofCore (norm_core G)

instance {k : Type*} [NormedField k] [NormedAlgebra k K] : NormedSpace k G.Lie where
  norm_smul_le c x := by
    rw [← algebraMap_smul K c x, (norm_core G).norm_smul, norm_algebraMap, norm_one, mul_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie
