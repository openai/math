module

public import OAI.NumberTheory.Langlands.AG.FlatDefs
public import Mathlib.RingTheory.RingHom.Etale

/-!
# Smooth and étale morphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

/-- Smooth morphism (includes representability by schemes) -/
abbrev Smooth (f : X ⟶ Y) := Locally RingHom.Smooth f

/-- Étale morphism (includes representability by schemes) -/
abbrev Etale (f : X ⟶ Y) := Locally RingHom.Etale f

/-- Formally unramified (includes representability by schemes) -/
abbrev FormallyUnramified (f : X ⟶ Y) := Locally RingHom.FormallyUnramified f

end OAI.NumberTheory.Langlands.AG
