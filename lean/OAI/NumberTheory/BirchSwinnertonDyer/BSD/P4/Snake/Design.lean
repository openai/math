module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Theme
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl.Design


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake

theorem exists_design {n : ℕ} (C : Fin (n+1) → Finset ℝ) (A : Fin n → Finset ℝ)
    (q : ∀ i : Fin n, Trio (C i.castSucc) (A i) (C i.succ))
    {b ℓ : ℝ} (hb : 0 < b) (hl : 0 < ℓ) (bw : ℝ) :
    ∃ T : Tempo, T.τ ≤ ℓ ∧ T.Firm (Finset.univ.biUnion C) bw ∧
      ∀ i : Fin n, T.For b (C i.castSucc) (A i) (C i.succ) := by
  exact Impl.design C A q hb hl bw

theorem Trio.design {L A B : Finset ℝ} (q : Trio L A B)
    {b ℓ : ℝ} (hb : 0 < b) (hl : 0 < ℓ) (bw : ℝ) :
    ∃ T : Tempo, T.τ ≤ ℓ ∧ T.Firm (L ∪ B) bw ∧ T.For b L A B := by
  let C : Fin 2 → Finset ℝ := fun i => if i.val = 0 then L else B
  obtain ⟨T,small,firm,links⟩ := exists_design (n:=1) C (fun _ => A)
    (by rintro ⟨_ | i,h⟩; exact q; omega) hb hl bw
  refine ⟨T,small,firm.sub ?_,links 0⟩
  intro x hx
  rw [Finset.mem_biUnion]
  rcases Finset.mem_union.mp hx with h|h
  · exact ⟨0, Finset.mem_univ _, h⟩
  · exact ⟨1, Finset.mem_univ _, h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake
