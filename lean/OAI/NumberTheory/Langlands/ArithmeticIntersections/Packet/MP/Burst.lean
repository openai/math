module

public import OAI.NumberTheory.Langlands.MP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits

/-!
# Repeated profiles on finite epoch sets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

namespace MP

open Langlands

section
variable {G ι : Type*} [TopologicalSpace G] [MeasurableSpace G]
variable (E : Finset ι) (f : Profile G)

def burst : MP G ι := ∑ i ∈ E, Finsupp.single i f

theorem burst_apply [DecidableEq ι] (i : ι) :
    burst E f i = if i ∈ E then f else 0 := by simp [burst, Finsupp.single_apply]

theorem burst_support : (burst E f).support ⊆ E := by
  classical
  intro i h
  rw [Finsupp.mem_support_iff, burst_apply] at h
  exact of_not_not fun k => h (ite_eq_right k)

theorem burst_eq_sup : burst E f = E.sup fun i => Finsupp.single i f := by
  classical
  refine le_antisymm ?_ (Finset.sup_le fun i h =>
    Finsupp.single_le_iff.mpr (by rw [burst_apply, ite_eq_left h]))
  intro i
  rw [burst_apply]
  split
  · rename_i h
    exact Finsupp.single_le_iff.mp (Finset.le_sup (f := fun j => Finsupp.single j f) h)
  · exact zero_le

@[simp] theorem burst_empty : burst (∅ : Finset ι) f = 0 := by simp [burst]

theorem burst_insert [DecidableEq ι] (i : ι) :
    burst (insert i E) f = Finsupp.single i f ⊔ burst E f := by
  simp [burst_eq_sup]

end

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

theorem burst_mass (E : Finset ι) (f : Profile G) : (burst E f).mass = E.card * f.mass := by
  simp [burst, mass_sum]

variable [T2Space G]

/-- Fill any mass by repeating a sufficiently thin strip. -/
theorem burst_fill {z : TimeGroup G} {P : Strip G → Prop} (hp : ∀ᶠ s in thin z, P s)
    {A : Set ι} (h : A.Infinite) {a : ℝ} (ha : 0 ≤ a) :
    ∃ (s : Strip G) (E : Finset ι), P s ∧ ↑E ⊆ A ∧ (burst E s.profile).mass = a := by
  rcases ha.eq_or_lt with rfl|ha
  · obtain ⟨s, hs⟩ := hp.exists
    exact ⟨s, ∅, hs, by simp, by simp⟩
  obtain ⟨s, ⟨_, n, en⟩, hs⟩ :=
    ((frequently_cell_mass_thin (Cell.frequently_mem z)
      (frequently_div_nat_mem_nhdsGT ha)).and_eventually hp).exists
  obtain ⟨E, sub, size⟩ := h.exists_subset_card_eq n
  refine ⟨s, E, hs, sub, ?_⟩
  have hn : (n : ℝ) ≠ 0 := fun e => s.mass_pos.ne' (by rw [en, e, div_zero])
  rw [burst_mass, size, s.mass_profile, en]
  field_simp

end MP
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
