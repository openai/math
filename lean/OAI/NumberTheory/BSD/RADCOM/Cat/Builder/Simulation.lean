module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Display
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Barr
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.ModelRaw

/-!
# Simulating seeds

This short bridge combines the Barr representation and raw
sheet construction. For mixed universes (e.g. `Hom` in `Type`),
one can combine the two directly as in this proof.

-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

namespace Seed
variable {O : Type 1} {Hom : O → O → Type 1} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type 1}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}

/-- A seed with weak pullbacks and a zero object has a sheet simulation. -/
theorem WeakPB.exists_simulation (pb : s.WeakPB)
    (Z : O) (hz : (⊤ : Cut Z) = ⊥) :
    ∃ (C : Sheet) (F : s.Display C),
      F.Simulation ∧ F.obj Z = 0 ∧ F.Intersection := by
  obtain ⟨m,h⟩ := pb.exists_model
  exact ⟨_, _, m.simulation Z hz, m.display_zero Z hz, m.intersection Z hz h⟩

end Seed

end OAI.NumberTheory.BSD.RADCOM.Builder
