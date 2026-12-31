module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile.SpaceCuts
import Mathlib.Data.Fintype.Order

/-!
# Directed unions of phase spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {k I J : Type} [NormedField k] [IsUltrametricDist k]

namespace Profile

theorem directed_union [Nonempty J] (s : J → Set I) (φ : J → Profile k I)
    (h : ∀ j, (φ j).Space (s j))
    (dir : ∀ i j, ∃ k, s i ⊆ s k ∧ φ i ≤ φ k ∧ s j ⊆ s k ∧ φ j ≤ φ k) :
    ∃ ψ : Profile k I, ψ.Space (⋃ j, s j) ∧ ∀ j, φ j ≤ ψ := by
  let ψ : Profile k I := fun t =>
    if g : ∃ j, t.On (s j) then φ g.choose t else 0
  have eq (j t) (ht : Test.On t (s j)) : ψ t = φ j t := by
    let g : ∃ i, t.On (s i) := ⟨j, ht⟩
    change (if g : ∃ i, t.On (s i) then _ else _) = _
    rw [dite_eq_left g]
    obtain ⟨k, sub, le, sub', le'⟩ := dir g.choose j
    rw [← (h k).face_eq (h j) sub' le', cut_of ht,
        ← (h k).face_eq (h g.choose) sub le, cut_of g.choose_spec]
  have hs : Directed (· ⊆ ·) s := by
    intro i j
    obtain ⟨k, ik, _, jk, _⟩ := dir i j
    exact ⟨k, ik, jk⟩
  have cutψ (j) : ψ.cut (s j) = φ j := by
    rw [← (h j).cut]
    ext t
    by_cases ht : t.On (s j) <;> simp [cut, ht]
    exact eq j t ht
  have space : ψ.Space (⋃ j, s j) := by
    refine ⟨?_, cut_eq_iff.mpr ?_, ?_⟩
    · let j := Classical.ofNonempty (α := J)
      exact (h j).nonempty.mono (Set.subset_iUnion s j)
    · intro t ht
      unfold ψ
      split
      · rename_i g
        exact False.elim (ht (g.choose_spec.mono (Set.subset_iUnion _ _)))
      · rfl
    · intro p hp
      choose pick hmem using fun i : p => Set.mem_iUnion.mp (hp.2 i.property)
      obtain ⟨j, hj⟩ := hs.finite_le pick
      have hj : (↑p : Set I) ⊆ s j := fun i hi => hj ⟨i, hi⟩ (hmem _)
      rw [← cut_cut_of ψ hj, cutψ]
      exact (h j).phase ⟨hp.1, hj⟩
  refine ⟨ψ, space, fun j => ?_⟩
  rw [← cutψ]
  exact cut_le space.nn _

end Profile

end OAI.NumberTheory.Langlands.BlochKato.Price
