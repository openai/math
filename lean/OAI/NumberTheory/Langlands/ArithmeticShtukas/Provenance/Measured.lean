module

public import OAI.NumberTheory.Langlands.DG.DMap.DMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

/-!
A matching of gauge spaces, and arrow reading both gauges.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Lab CategoryTheory

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}

/-- Admission & reading. The matching is on complex polarization
parameters in the respective open tubes.
Total from source; arrow reads in all matched gauges.
Here all comparisons have ratio 1. -/
structure Measured (A : Venue L) (B : Venue M)
    (R : (ι → ℂ) → (κ → ℂ) → Prop)
    (f : A.C ⟶ B.C) : Prop where
  meets : ∀ z ∈ L.tube, ∃ w ∈ M.tube, R z w
  reads : ∀ z ∈ L.tube, ∀ w ∈ M.tube, R z w →
    f.Shows (A.P.price z) (B.P.price w) 1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
