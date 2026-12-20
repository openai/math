module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVE
public import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Existence of universal vector extensions -/

@[expose] public section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

class UVExists : Prop where
  nonempty {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {A : AGp (Sp R)} (hA : A.AbVar) : Nonempty A.UVE

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
