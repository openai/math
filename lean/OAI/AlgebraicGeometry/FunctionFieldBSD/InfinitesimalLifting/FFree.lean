module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

/-- Finite flat modules are free. -/
def FFree (R : Type) [CommRing R] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M],
    Module.Free R M

lemma FFree.pid (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] : FFree R :=
  fun _ => inferInstance

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
