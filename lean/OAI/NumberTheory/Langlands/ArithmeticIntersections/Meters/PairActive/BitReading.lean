module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reading
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues

/-!
# Binary activation gives PairActive
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open _root_.NumberField

variable {F : GField} {L : Type} {y : L → 𝓞 F}

/-- The splitting can even depend on v. Only that the bit step has
norm 1 is needed. -/
theorem PairActive.of_bit (h : ∀ v : FinPlace F, ∃ (B : Type) (e : (B × Bool) ≃ L), ∀ b,
    v.toPlace.abv ((y (e (b, true)) - y (e (b, false)) : 𝓞 F) : F) = 1) :
    PairActive y := by
  intro v
  obtain ⟨B,e,g⟩ := h v
  let j (x : L) := e ((e.symm x).1, !(e.symm x).2)
  refine ⟨j, fun x => by simp [j], fun x => ?_⟩
  rw [← v.abv_int_lt_one_iff]
  refine not_lt.mpr (ge_of_eq ?_)
  obtain ⟨⟨b,t⟩, rfl⟩ := e.surjective x
  simp only [j, Equiv.symm_apply_apply]
  cases t
  · rw [← neg_sub]
    exact (v.toPlace.abv.map_neg ((y (e (b, true)) - y (e (b, false)) : 𝓞 F) : F)).trans (g b)
  · exact g b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
