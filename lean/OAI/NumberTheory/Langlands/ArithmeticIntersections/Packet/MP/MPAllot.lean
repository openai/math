module

public import OAI.NumberTheory.Langlands.MP
import OAI.NumberTheory.Langlands.MPMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits

/-!
# Allotting masses to epochs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace MP

open Langlands

open Set

section

variable {G ι : Type*} [TopologicalSpace G] [MeasurableSpace G]
variable {f g : MP G ι}

/-- Sup and sum agree across disjoint epoch sets. -/
theorem add_eq_sup_epochs (e : Disjoint f.support g.support) : f + g = f ⊔ g := by
  ext1 i
  change f i + g i = f i ⊔ g i
  by_cases h : i ∈ f.support
  · rw [Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp e h), add_zero]
    exact (sup_eq_left.mpr zero_le).symm
  · rw [Finsupp.notMem_support_iff.mp h, zero_add]
    exact (sup_eq_right.mpr zero_le).symm

theorem sum_eq_sup_epochs {κ : Type*} {u : κ → MP G ι}
    (e : Pairwise fun i j => Disjoint (u i).support (u j).support) (s : Finset κ) :
    ∑ i ∈ s, u i = s.sup u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sup_insert, ← ih]
    apply add_eq_sup_epochs
    rw [Finset.disjoint_left]
    intro j hj
    rw [Finsupp.notMem_support_iff, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    exact Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp (e (by rintro rfl; exact h hk)) hj)

end

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

theorem mass_sup_epochs {f g : MP G ι} (e : Disjoint f.support g.support) :
    (f ⊔ g).mass = f.mass + g.mass := by rw [← add_eq_sup_epochs e, mass_add]

variable [T2Space G]

/-- Allot masses on distinct epochs, avoiding the given finite supports. -/
theorem allot {A : Set ι} (h : A.Infinite) {κ : Type} [Finite κ]
    (s : κ → Finset ι) (m : κ → ℝ) (hm : ∀ i, 0 ≤ m i) :
    ∃ u : κ → MP G ι, (∀ i, (u i).mass = m i ∧ (u i).Jordan ∧
      ↑(u i).support ⊆ A ∧ Disjoint (u i).support (s i)) ∧
      Pairwise fun i j => Disjoint (u i).support (u j).support := by
  choose f jf mf using fun i => exists_jordan_mass (G := G) (hm i)
  let B : Set ι := A \ ⋃ i, (s i : Set ι)
  have b : B.Infinite := h.sdiff (finite_iUnion fun i => (s i).finite_toSet)
  obtain ⟨g, inj⟩ := Countable.exists_injective_nat κ
  let e : κ ↪ B := Function.Embedding.trans ⟨g, inj⟩ (Set.Infinite.natEmbedding B b)
  let u : κ → MP G ι := fun i => Finsupp.single (e i).val (f i)
  have sub {i v} (k : v ∈ (u i).support) : v = (e i).val := by
    classical
    by_contra ne
    exact Finsupp.mem_support_iff.mp k (by simp [u, Ne.symm ne])
  refine ⟨u, ?_, ?_⟩
  · intro i
    refine ⟨(mass_single _ _).trans (mf i), (jordan_single _ _).mpr (jf i),
      fun v k => ?_, Finset.disjoint_left.mpr fun v k => ?_⟩
    · rw [sub k]; exact (e i).prop.1
    · rw [sub k]
      exact fun hi => (e i).prop.2 (mem_iUnion.mpr ⟨i, hi⟩)
  · exact fun i j ne => Finset.disjoint_left.mpr fun _ k l =>
      ne (e.injective (Subtype.ext ((sub k).symm.trans (sub l))))

end MP
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
