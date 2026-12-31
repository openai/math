module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm

/-! Swarm under rebracketing. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Supply

open scoped Ac

open Filter
variable {I : Type} {M : Machine I} {s : Station I} {a b : Batch M.N} {x : Qty}

theorem pull_swarm (e : Rib a b) (h : Swarm s x b) : Swarm s x a := by
  have u : a.use = b.use := by
    funext i
    ext
    simp only [Batch.use, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [← (e.val i).reindex.exists_congr_right]
    simp only [word, (e.val i).degree]
  refine ⟨⟨?_, by rw [u]; exact h.allowed, by rw [u]; exact h.spare⟩, h.white, ?_⟩
  · obtain ⟨y,r,t⟩ := h.width
    refine ⟨y,r,t.mono fun i hi j => ?_⟩
    simpa only [word, (e.val i).degree] using hi ((e.val i).reindex j)
  obtain ⟨c,t⟩ := h.markers
  refine ⟨c,t.mono fun i hi => ?_⟩
  obtain ⟨m,r,h⟩ := hi
  refine ⟨fun j => m ((e.val i).reindex j), fun j => ?_,?_⟩
  · simpa only [word, (e.val i).degree] using r ((e.val i).reindex j)
  rw [← (e.val i).reindex.sum_comp] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
  rw [(M.bench i).rank_eq ((M.bench i).F.iso ((e.val i).iso j))]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
