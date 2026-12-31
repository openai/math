module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Length of a tuple set

Helper to state PP bounds (`Catalog.RawMixed`) in a measured category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {X : C} {ι : Type} [Finite ι]

/-- Length in the biproduct, if the tuple set represents a subobject.
Zero otherwise. -/
def sbSize (s : Set (ι → El X)) : ℝ := by
  classical
  exact if h : ∃ T : Sb (bipro (fun _ : ι => X)), ∀ x, x ∈ s ↔ bipro.tuple x ∈ T
    then rk h.choose else 0

theorem sbSize_eq {s : Set (ι → El X)} (T : Sb (bipro (fun _ : ι => X)))
    (h : ∀ x, x ∈ s ↔ bipro.tuple x ∈ T) :
    sbSize s = rk T := by
  rw [sbSize]
  split
  · next he =>
      congr 1
      ext y
      have h' := (he.choose_spec _).symm.trans (h (fun i => bipro.proj (fun _ : ι => X) i y))
      simpa using h'
  · next he => exact (he ⟨T, h⟩).elim

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
