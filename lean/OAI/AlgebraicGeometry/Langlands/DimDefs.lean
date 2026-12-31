module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Height

/-!
# Dimension predicates
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands

/-- Pure dimension of an affinoid: local dimension constant at maximal ideals. -/
def Affinoid.PureDim (A : Type*) [CommRing A] (d : ℕ) : Prop :=
  ∀ (m : Ideal A), m.IsMaximal → m.height = d

/-- An integral normal affinoid curve. -/
def Berk.IsCurve (A : Type*) [CommRing A] : Prop :=
  IsDedekindDomain A ∧ ¬ IsField A

end OAI.AlgebraicGeometry.Langlands
