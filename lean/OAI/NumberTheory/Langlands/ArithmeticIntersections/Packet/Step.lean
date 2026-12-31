module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
public import OAI.NumberTheory.Langlands.Profile.Splits

/-!
# Extracting small corner tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable [T2Space G]

lemma step_test {f : Profile G} {s t : Strip G} (h : Test f s t)
    (F : Profile G → ℝ) {X : Profile G} (hf : F 0 < F X) :
    ∃ Y u, Y + u ≤ X ∧ F Y < F (Y + u) ∧
      ∃ s' t', Test f s' t' ∧ u ≤ s'.profile ∧ s'.mass = s.mass ∧ t'.mass = t.mass := by
  by_contra hn
  apply hf.not_ge
  refine Profile.splits_all.step (a := 0) (b := X) trivial trivial zero_le
    (fun y => F y ≤ F 0) le_rfl ?_
  intro z _
  obtain ⟨x,hx⟩ := s.cell.nonempty
  let w := x⁻¹ * z
  let r (t : Strip G) : Strip G := { t with cell := t.cell.right w }
  have hz : z ∈ (r s).cell.set := by
    change z*w⁻¹ ∈ s.cell.set
    simpa [w, ← mul_assoc]
  have ht : Test f (r s) (r t) := by
    simp only [Test, r, Cell.closure_right, mem_preimage]
    intro a ha b hb
    simpa [← mul_assoc] using h _ ha _ hb
  have hr (t : Strip G) : (r t).mass = t.mass := by
    simp only [r, Strip.mass_eq, Cell.area_right]
  refine ⟨_,(r s).cell.isOpen.mem_nhds hz,s.age,s.pos,?_⟩
  intro c d _ _ _ hcd hd hu hu' hc
  apply le_trans _ hc
  by_contra! hcd'
  apply hn
  refine ⟨c,d-c, by rwa [add_tsub_cancel_of_le hcd], by rwa [add_tsub_cancel_of_le hcd],
    _,_, ht, ?_, hr _, hr _⟩
  intro y
  by_cases hy : y ∈ support (d-c)
  · rw [Strip.profile_apply, indicator_of_mem (hu hy)]
    exact hu' y
  rw [notMem_support.mp hy]
  exact (r s).profile.nonneg y

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
