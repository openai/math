module
public import OAI.NumberTheory.BSD.Central.Arith.Defs
public import OAI.NumberTheory.BSD.Central.Point.Core

/-!
# Support condition for a residue point
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C07.Frob
open RankCircuits RankCircuits.EC ShaFiniteness

/-- The point sees arbitrarily short reductions at the selected place. -/
def Supported (S : ArithSys) (P : S.A.Point) {p : Nat.Primes}
    (e : ℂ ≃+* Cp p) : Prop :=
  ∀ (F : Amb) [NumberField F] (t : ℝ), 0 < t → ∀ (B : S.A.Bundle),
    Function.Bijective (P.F.map ((S.spot ((World.fin e).spot F)).proj t B.obj))

end OAI.NumberTheory.BSD.C07.Frob
