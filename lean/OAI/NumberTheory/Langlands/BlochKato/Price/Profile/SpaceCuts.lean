module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Space
public import OAI.NumberTheory.Langlands.BlochKato.Price.Cut

/-!
# Combining phases on patches
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s t : Set I} {φ ψ : Profile k I}

namespace Profile

theorem Realized.nn (h : φ.Realized s) : 0 ≤ φ :=
  h.elim fun C hC => hC ▸ C.profile_nonneg

theorem Realized.cut (h : φ.Realized s) : φ.cut s = φ := by
  obtain ⟨C, rfl⟩ := h
  exact C.profile_cut

theorem Phase.realized (h : φ.Phase s) : φ.Realized s := h.1

theorem Phase.nn (h : φ.Phase s) : 0 ≤ φ := h.realized.nn

theorem Phase.cut (h : φ.Phase s) : φ.cut s = φ := h.realized.cut

theorem Phase.eq (h : φ.Phase s) (r : ψ.Realized s) (le : φ ≤ ψ) : φ = ψ :=
  le_antisymm le (h.2 r le)

omit [IsUltrametricDist k] in
theorem cut_le_cut {φ ψ : Profile k I} (hs : s.Nonempty)
    (h : ∀ p, Active s p → φ.cut p ≤ ψ.cut p) :
    φ.cut s ≤ ψ.cut s := by
  intro u
  by_cases hu : u.On s
  · obtain ⟨p, hp, hup⟩ := hu.exists_active hs
    simpa only [cut_of hu, cut_of hup] using h p hp u
  · rw [cut_missing hu, cut_missing hu]

namespace Space

theorem face (h : φ.Space s) (sub : t ⊆ s) (ne : t.Nonempty) :
    (φ.cut t).Space t where
  nonempty := ne
  cut := cut_cut_of _ (by rfl)
  phase hp := by
    rw [cut_cut_of _ hp.2]
    exact h.phase ⟨hp.1, hp.2.trans sub⟩

theorem nn (h : φ.Space s) : 0 ≤ φ := by
  intro u
  change 0 ≤ _
  by_cases hu : u.On s
  · obtain ⟨p, hp, hup⟩ := hu.exists_active h.nonempty
    rw [← cut_of (φ := φ) hup]
    exact (h.phase hp).nn u
  · rw [← h.cut, cut_missing hu]

theorem eq (h : φ.Space s) (h' : ψ.Space s) (le : φ ≤ ψ) : φ = ψ := by
  refine le_antisymm le ?_
  rw [← h.cut, ← h'.cut]
  exact cut_le_cut h.nonempty fun p hp =>
    le_of_eq ((h.phase hp).eq (h'.phase hp).realized (cut_mono le p)).symm

theorem face_eq (h : φ.Space s) (h' : ψ.Space t) (sub : t ⊆ s) (le : ψ ≤ φ) :
    φ.cut t = ψ :=
  (h'.eq (h.face sub h'.nonempty) (le_cut h'.cut le)).symm

end Space
end Profile

end OAI.NumberTheory.Langlands.BlochKato.Price
