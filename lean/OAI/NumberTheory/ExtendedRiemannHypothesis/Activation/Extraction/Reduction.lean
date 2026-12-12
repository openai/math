module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Pricing

/-!
# Residue cost comparison assumption

Used in extraction for both digit copies and the auxiliary prime.
-/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

/-- Integral tensors do not get more expensive under reduction.
In particular the pressure of the catalyst system in characteristic zero
can be bounded below after reduction. -/
@[expose] public def IsReduction {A R k : Type} [Field A] [CommRing R] [Field k]
    (P : Pricing R A) (ρ : R →+* k) (J : ColdPrice k) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → R),
    J.val L (ρ ∘ T) ≤ P.price.val L (P.map ∘ T)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
