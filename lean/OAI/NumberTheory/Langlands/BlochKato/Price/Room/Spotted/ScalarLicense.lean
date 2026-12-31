module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Scalar
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios

/-!
# Licensing scalar prescriptions

A profile realized on the same set of positions dominates that of
a scalar room iff its ordinary prices are those prescribed.

Here is the room comparison, abstracted over the scalar presentation.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
  {C : Room k s} {φ : Profile k I}

/-- Ordinary prices suffice for licensing a scalar room. -/
theorem Room.Spotted.license (scalar : C.Spotted) (h : φ.Realized s) :
    C.profile ≤ φ ↔ ∀ x : Plain k I, x.On s → C.h (C.draw x) = φ x.test := by
  obtain ⟨D, rfl⟩ := h
  constructor
  · intro le x on
    rw [D.profile_plain on]
    exact plain_eq_of_le le_rfl le_rfl (fun t _ => le t) on
  intro eq t
  by_cases ht : t.On s
  swap
  · simp [Room.profile, ht]
  apply C.profile_le ht
  intro z
  choose u hu e using fun i => scalar (z i)
  have go (P : Pencil k I) (on : P.On s) :
      C.h (C.eval P z) = D.h (D.eval P (D.draw ∘ u)) := by
    have b := blot_on on hu
    rw [← show C.draw ∘ u = z from funext e, h_blot, h_blot, eq _ b, D.profile_plain b]
  rw [ratio, go _ ht.1, go _ ht.2]
  exact D.ratio_le_profile ht _

end OAI.NumberTheory.Langlands.BlochKato.Price
