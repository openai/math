module

public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Theorems

/-!
# Complete profiles on a pair of positions of a room

A stronger reading of "profiles of rooms on an ordered pair".
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions

/-- Like Classification, but including rooms with further positions,
reading off their complete profile on the designated pair. -/
def CompleteClassification : Prop :=
  ∀ {k I : Type} [NormedField k] [IsUltrametricDist k] [DecidableEq I]
    {i j : I} (_ : i ≠ j) {w : ℝ} (_ : 0 < w) (p : Profile k I),
    (∃ (s : Set I) (R : Room k s), i ∈ s ∧ j ∈ s ∧
      R.width {i, j} = w ∧ R.profile.cut {i, j} = p) ↔
    (∃ (C : Venue (o k)) (r : Rank C), r.Pays w ∧ r.profile i j w = p)

theorem complete_of_home (classify : Classification)
    (home : ∀ {k I : Type} [NormedField k] [IsUltrametricDist k]
      {s : Set I} (R : Room k s) {p : Finset I}, Active s p →
      ∃ D : Room k (p : Set I), D.profile = R.profile.cut p ∧ D.width p = R.width p) :
    CompleteClassification := by
  intro k I _ _ _ i j ne w hw p
  rw [← classify ne hw p]
  constructor
  · rintro ⟨s, R, hi, hj, e, rfl⟩
    have a : Active s {i, j} :=
      ⟨⟨i, by simp⟩, by simpa [Set.insert_subset_iff] using And.intro hi hj⟩
    have t := home R a
    rw [Finset.coe_insert, Finset.coe_singleton, e] at t
    obtain ⟨D, g, d⟩ := t
    exact ⟨D, d, g⟩
  · rintro ⟨R, e, rfl⟩
    refine ⟨_, R, by simp, by simp, e, ?_⟩
    funext t
    by_cases h : t.On {i, j} <;> simp [Profile.cut, Room.profile, h]

end OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions
