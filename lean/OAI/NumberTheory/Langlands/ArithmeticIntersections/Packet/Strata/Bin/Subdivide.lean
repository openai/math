module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Pane
public import OAI.NumberTheory.Langlands.JPartition.Partition

/-!
# Finite subdivisions of bins up to null sets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open scoped NNReal
open Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
open TimeGroup _root_.MeasureTheory Filter Topology

theorem Bin.subdivide [T2Space G] [SecondCountableTopology G]
    (b : Bin G) (P : Bin G → Prop)
    (h : ∀ z ∈ closure b.set, ∃ U ∈ 𝓝 z, ∀ c : Bin G, c ≤ b → closure c.set ⊆ U → P c) :
    ∃ (I : Type) (_ : Fintype I) (c : I → Bin G),
      (∀ i, c i ≤ b) ∧ (Pairwise fun i j => Disjoint (c i).set (c j).set) ∧
        (∑ i, (c i).area = b.area) ∧ ∀ i, P (c i) := by
  obtain ⟨D, hD⟩ := JPartition.exists_mesh b.jordanSet
    (fun S => ∀ c : Bin G, c ≤ b → closure c.set ⊆ S → P c)
    (fun z hz => by
      obtain ⟨U, hU, hu⟩ := h z hz
      exact ⟨U, hU, fun _ hs _ hc hc' => hu _ hc (hc'.trans hs)⟩)
  let c (i : D.ι) : Bin G :=
    ⟨interior (D.cell i), isOpen_interior, (D.jordanSet_cell i).interior⟩
  have le i : c i ≤ b := interior_subset.trans (D.cell_subset i)
  refine ⟨_, inferInstance, c, le, ?_, ?_, fun i =>
    hD i _ (le i) (closure_mono interior_subset)⟩
  · exact fun i j ne => (D.disjoint_cell ne).mono interior_subset interior_subset
  · have e i : (c i).area = (kappa G).real (D.cell i) :=
      congrArg _ (D.jordanSet_cell i).measure_interior
    simp_rw [e]
    exact (measureReal_iUnion_fintype D.disjoint_cell
      (fun i => (D.jordanSet_cell i).measurableSet)
      (fun i => (D.jordanSet_cell i).measure_lt_top.ne)).symm.trans
      (congrArg (kappa G).real D.iUnion_cell)

end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
