module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios

/-!
# Complete price: `:rooms:complete`
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

/-- Check well-defined supremum with positive denominator (even though Lean's definition
uses a totalization). -/
theorem Room.price_supremum {k I : Type} [NormedField k] [IsUltrametricDist k]
    {s : Set I} (C : Room k s) (t : Test k I) (ht : t.On s) (hne : t.P ≠ 0) :
    {z | 0 < C.h (C.eval t.Q z)}.Nonempty ∧
    IsLUB ((C.ratio t) '' {z | 0 < C.h (C.eval t.Q z)}) (C.profile t) := by
  have pos : ∃ z, 0 < C.ratio t z := by
    by_contra! h
    exact (C.profile_pos ht hne).not_ge (C.profile_le ht h)
  obtain ⟨z,hz⟩ := pos
  have hp : 0 < C.h (C.eval t.Q z) := by
    refine (C.charge.nn _).lt_of_ne ?_
    intro e
    simp [Room.ratio, ← e] at hz
  refine ⟨⟨z,hp⟩, ?_, ?_⟩
  · rintro _ ⟨y,-,rfl⟩
    exact C.ratio_le_profile ht y
  · intro b hb
    apply C.profile_le ht
    intro y
    rcases (C.charge.nn (C.eval t.Q y)).eq_or_lt with e | e
    · change 0 = C.h _ at e
      rw [Room.ratio, ← e, div_zero]
      exact hz.le.trans (hb ⟨z,hp,rfl⟩)
    · exact hb ⟨y,e,rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.Price
