module

public import Mathlib.RingTheory.Finiteness.Projective

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- The property of being a finite projective module. -/
structure FiniteProjective (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Prop where
  finite : Module.Finite R M
  projective : Module.Projective R M

end OAI.NumberTheory.Langlands
