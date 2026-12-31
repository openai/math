module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs

/-! # Finite unramified maps (branches) -/

public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y : Space k}

/-- A finite unramified map. -/
structure Branch (f : X ⟶ Y) : Prop where
  finiteMap : FiniteMap f
  diagonal : OpenImm (Space.diagonal f)

end OAI.NumberTheory.Langlands.AG
