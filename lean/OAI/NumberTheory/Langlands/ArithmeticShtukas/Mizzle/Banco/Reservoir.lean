module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.QuietMask
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Fire

/-!
# Regrouping criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open _root_.CategoryTheory LatticeModifications Cache DG

open Supply PIT Emission Cuisine Cache.Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]
variable {M : Type} [GeneralizedBooleanAlgebra M]

namespace Banco

variable {h : Perch x U F G m} {t : Trolley h M}

open Pane

/-- Remasks with quiet cash live on the raw rack. -/
structure Rainbow (void P : M → Prop) (t : Trolley h M) : Prop where
  skirt : Skirt void P
  quiet {Ω} : P Ω → QuietMask void (cart t Ω)
  day {Ω} : P Ω → Day (cart t Ω)

/-- Remasks activate on the actual rack. -/
structure Sparkles (P : M → Prop) (t : Trolley h M) : Prop where
  fire {Ω} : P Ω → Fire (cart t Ω)
  safe {Ω} : P Ω → (cart t Ω).Safe

/-- Positive decomposition from receipts first on raw hull, then after safety on rack. -/
class ReservoirLaw : Prop where
  drain {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}] {M : Type} [GeneralizedBooleanAlgebra M]
    {h : Perch x U F G m} {t : Trolley h M} {void P} :
    Rainbow void P t → RawCuts P t ∧ (Sparkles P t → RackCuts P t)

end Banco
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
