module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Delivery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI

/-!
# Hatching marks in a finite-range mixture
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


variable {L : Type} [Finite L]

/-- On one view, the mixture agrees with a fixed raster of the family
eventually through the scales. -/
private lemma single (w : View V) {s : ℕ → Raster V L}
    (fin : (Set.range s).Finite) : ∃ g, w.Free (mix s) (s g) := by
  let h (σ) := s (w.i σ).2.2

  have e : ∀ᶠ σ in through, ∃ r ∈ Set.range s, w.showAt r σ = w.showAt (mix s) σ :=
    .of_forall fun σ => ⟨h σ, ⟨_,rfl⟩, rfl⟩
  obtain ⟨_, ⟨g,rfl⟩, k⟩ := (Ultrafilter.eventually_exists_mem_iff fin).mp e
  exact ⟨g, (w.free_iff ..).mpr (.of_eventually ((View.often.mpr k).mono
    (fun _ eq => eq.le)))⟩

lemma hatch_marks [Nonempty L] [SaveAPI] (t : Lot) {y : L → t.X}
    {s : ℕ → Raster V L} (fin : (Set.range s).Finite)
    (m : ∀ g, t.Marks (s g) y) : t.Marks (mix s) y := by
  refine ⟨(m 0).valid, ?_, ?_⟩
  · intro w
    obtain ⟨g,h⟩ := single w fin
    exact ((m g).typed w).more h
  · intro w i
    obtain ⟨g,h⟩ := single w fin
    exact ((m g).tag w i).more h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
