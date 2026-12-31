module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Pane
public import OAI.NumberTheory.Langlands.TimeGrid
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Fine grids of cells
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

variable (G) in
/-- Sequence of doubly trimmed cells (core in cell). -/
structure Grid where
  D : ℕ → JGrid (kappa G)
  fine : JGrid.Fine D
  rect : ∀ n i, IsOpenRect ((D n).cell i) ∧ IsOpenRect ((D n).core i)

theorem Grid.exists [T2Space G] [SecondCountableTopology G] : Nonempty (Grid G) := by
  obtain ⟨D, f, _, r⟩ := TimeGroup.exists_fine G
  exact ⟨⟨D, f, r⟩⟩

namespace Grid

variable (D : Grid G)

abbrev Idx (n) := (D.D n).ι

def cell (n) (i : D.Idx n) : Cell G :=
  ⟨_, (D.rect n i).1, (D.D n).nonempty_cell i⟩
def core (n) (i : D.Idx n) : Cell G :=
  ⟨_, (D.rect n i).2, (D.D n).nonempty_core i⟩

theorem closure_core (n) (i : D.Idx n) :
    closure (D.core n i).set ⊆ (D.cell n i).set :=
  (D.D n).closure_core_subset i

theorem disjoint_cell (n) : Pairwise fun i j => Disjoint (D.cell n i).set (D.cell n j).set :=
  (D.D n).disjoint_cell

theorem disjoint_core (n) : Pairwise fun i j => Disjoint (D.core n i).set (D.core n j).set :=
  (D.D n).disjoint_core

/-- If cells cover all sufficiently small grid cores, they cover almost
every point (eventually). -/
theorem cover (b : Bin G) {I : ℕ → Type} (c : ∀ n, I n → Cell G)
    (h : ∀ x ∈ b.set, ∃ U ∈ 𝓝 x, ∀ n i, closure (D.cell n i).set ⊆ U →
      ∃ j, (D.core n i).set ⊆ (c n j).set) :
    ∀ᵐ x ∂kappa G, x ∈ b.set → ∀ᶠ n in atTop, ∃ i, x ∈ (c n i).set := by
  filter_upwards [D.fine.ae_cover] with x hx hxb
  obtain ⟨U, hU, hu⟩ := h x hxb
  filter_upwards [hx, D.fine.eventually_subset hU] with n hn hsmall
  obtain ⟨i, hi⟩ := hn
  obtain ⟨j, hj⟩ := hu n i (hsmall i hi)
  exact ⟨j, hj hi⟩

end Grid

theorem area_sum {I : Type} [Fintype I] (c : I → Cell G)
    (hd : Pairwise fun i j => Disjoint (c i).set (c j).set) :
    ∑ i, (c i).area = (kappa G).real (⋃ i, (c i).set) :=
  (measureReal_iUnion_fintype hd (fun i => (c i).jordanSet.measurableSet)
    (fun i => (c i).jordanSet.measure_lt_top.ne)).symm

theorem tendsto_area_sum (b : Bin G) {I : ℕ → Type} [∀ n, Fintype (I n)]
    (c : ∀ n, I n → Cell G)
    (hd : ∀ n, Pairwise fun i j => Disjoint (c n i).set (c n j).set)
    (hb : ∀ n i, (c n i).set ⊆ b.set)
    (h : ∀ᵐ x ∂kappa G, x ∈ b.set → ∀ᶠ n in atTop, ∃ i, x ∈ (c n i).set) :
    Tendsto (fun n => ∑ i, (c n i).area) atTop (𝓝 b.area) := by
  simp_rw [fun n => area_sum (c n) (hd n)]
  have hs n := iUnion_subset (hb n)
  have t : Tendsto (fun n => kappa G (⋃ i, (c n i).set)) atTop (𝓝 (kappa G b.set)) := by
    refine tendsto_measure_of_ae_tendsto_indicator atTop b.jordanSet.measurableSet
      (fun n => .iUnion fun i => (c n i).jordanSet.measurableSet)
      b.jordanSet.measurableSet b.jordanSet.measure_lt_top.ne (.of_forall hs) ?_
    filter_upwards [h] with x hx
    by_cases hxb : x ∈ b.set
    · exact (hx hxb).mono (fun n hn => iff_of_true (mem_iUnion.mpr hn) hxb)
    · exact .of_forall fun n => iff_of_false (fun hn => hxb (hs n hn)) hxb
  exact (ENNReal.tendsto_toReal b.jordanSet.measure_lt_top.ne).comp t

end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
