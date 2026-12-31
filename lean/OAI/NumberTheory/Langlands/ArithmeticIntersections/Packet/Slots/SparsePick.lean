module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Sparse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# Selecting a maximal sparse sample
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}

namespace Slots

variable {A : Slots G ι S} {P Q : Chart G ι} {tax : ℝ} {u : Set (Vote G ι)} {v : Vote G ι}

theorem sparse_empty : A.Sparse P Q tax ∅ := by
  intro s sub
  have h : s = ∅ := Finset.coe_eq_empty.mp (subset_empty_iff.mp sub)
  rw [h, Finset.sum_empty, zero_mul]
  exact Cut.rk_nonneg _

theorem Sparse.insert (h : A.Sparse P Q tax u)
    (e : v.s.mass * tax ≤ (A.piece P Q v).gap (A.draw P Q u)) :
    A.Sparse P Q tax (insert v u) := by
  classical
  intro s sub
  by_cases m : v ∈ s
  · have k : (↑(s.erase v) : Set (Vote G ι)) ⊆ u := by
      intro w hw
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hw
      exact (sub mem).resolve_left ne
    have p : A.piece P Q v ⊔ A.draw P Q (s.erase v) ≤ A.draw P Q s :=
      sup_le (A.piece_le_draw P Q m) (A.draw_mono P Q (Finset.erase_subset ..))
    refine le_trans ?_ (Cut.rk_mono p)
    rw [Cut.rk_sup_eq, ← Finset.add_sum_erase _ _ m, add_mul]
    exact add_le_add (e.trans (Cut.gap_mono le_rfl (A.draw_mono P Q k))) (h _ k)
  · refine h _ (fun w mw => (sub mw).resolve_left ?_)
    rintro rfl
    exact m mw

variable (A P Q)

theorem pick_sparse (E : Set (Vote G ι)) (ht : 0 ≤ tax) :
    ∃ u ⊆ E, A.Sparse P Q tax u ∧
      ∀ v ∈ E, (A.piece P Q v).gap (A.draw P Q u) ≤ v.s.mass * tax := by
  let R := {u | u ⊆ E ∧ A.Sparse P Q tax u}
  suffices h : ∃ u, ∅ ⊆ u ∧ Maximal (fun u => u ∈ R) u by
    obtain ⟨u, _, ⟨sub, sparse⟩, maximal⟩ := h
    refine ⟨u, sub, sparse, fun v mv => ?_⟩
    by_contra! h
    have le := maximal (show insert v u ∈ R from
      ⟨insert_subset mv sub, sparse.insert h.le⟩) (subset_insert ..)
    rw [Cut.gap_eq_zero.mpr (A.piece_le_draw P Q (le (mem_insert ..)))] at h
    exact h.not_ge (mul_nonneg v.s.mass_pos.le ht)
  refine zorn_subset_nonempty R ?_ ∅ ⟨empty_subset _, sparse_empty⟩
  intro c sub chain ne
  refine ⟨⋃₀ c, ⟨sUnion_subset (fun _ h => (sub h).1), ?_⟩, fun _ => subset_sUnion_of_mem⟩
  intro s hs
  have k : ∃ u ∈ c, ↑s ⊆ u := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa [Set.Nonempty] using ne
    | insert v s _ ih =>
      rw [Finset.coe_insert] at *
      obtain ⟨⟨t, mt, vt⟩, h⟩ := insert_subset_iff.mp hs
      obtain ⟨r, mr, sr⟩ := ih h
      obtain ⟨u, mu, a, b⟩ := chain.directedOn t mt r mr
      exact ⟨u, mu, insert_subset (a vt) (sr.trans b)⟩
  obtain ⟨u, mu, h⟩ := k
  exact (sub mu).2 s h

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
