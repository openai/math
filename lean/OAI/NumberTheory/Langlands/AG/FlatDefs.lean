module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Flat morphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

/-- Flat morphism (includes representability by schemes) -/
abbrev Flat (f : X ⟶ Y) := Locally RingHom.Flat f

end OAI.NumberTheory.Langlands.AG
