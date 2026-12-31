module

public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Copy arrays
-/

@[expose] public section

noncomputable section

/-- Array of copies of `E`. -/
abbrev OAI.NumberTheory.Langlands.copies (I : Type*) [Finite I] {C : Ac} (E : C) :=
  bipro (fun _ : I => E)
