module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Pi
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Rank
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Slope

/-! Additivity of rank on finite products. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {ι : Type} [Fintype ι] {Y : ι → Type}
  [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (Y i)]
  (B : ∀ i, ACloud E (Y i))

theorem pi_H (r) : (pi B).H r = ∑ i, (B i).H r := by
  classical
  let A := (pi B).ball r
  let T (s : Finset ι) : Set (∀ i, Y i) := {x | ∀ i ∈ s, x i ∈ (B i).ball 1}
  have eqn (s) : E.h A (T s) = ∑ i ∈ s, (B i).H r := by
    induction s using Finset.induction_on with
    | empty => simp [T,E.h_univ]
    | @insert i s hi ih =>
      let f (p : Y i × (∀ j, Y j)) := Function.update p.2 i p.1
      have e : E.Equivar f := by
        intro m p
        funext j
        by_cases h : j = i
        · subst j
          simp [f]
        · simp [f,h]
      have rng : f '' ((B i).ball r ×ˢ A) = A := by
        apply Subset.antisymm
        · rintro _ ⟨p,⟨u,v⟩,rfl⟩ j
          by_cases h : j = i
          · subst j
            simpa [f]
          · simpa [f,h] using v j
        · exact fun x w => ⟨(x i,x),⟨w i,w⟩,by simp [f]⟩
      have pre : f ⁻¹' T (insert i s) = (B i).ball 1 ×ˢ T s := by
        ext p
        simp only [f,T, mem_preimage, mem_ofPred_eq, Finset.forall_mem_insert,
          Function.update_self, mem_prod]
        refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
        have : j ≠ i := by rintro rfl; exact hi hj
        simp [this]
      rw [Finset.sum_insert hi, ← rng, ← e.h_preimage, pre,
          ((B i).stable _).h_prod ((pi B).stable _)
           ⟨_,(B i).zero _⟩ ⟨_,(pi B).zero _⟩,ih]
      rfl
  have := eqn Finset.univ
  simp only [T,Finset.mem_univ,forall_const] at this
  exact this

theorem pi_rank : (pi B).rank = ∑ i, (B i).rank := by
  refine tendsto_nhds_unique (pi B).tendsto_rank ?_
  simp_rw [pi_H, div_eq_mul_inv, Finset.sum_mul]
  exact tendsto_finsetSum _ fun i _ => (B i).tendsto_rank

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
