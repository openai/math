module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Goods
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Tint

/-!
# Raw and real cuts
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

variable {h : Perch x U F G m}

/-- Remask without changing moon, heights or recipe. -/
abbrev cart (t : Trolley h M) (Ω : M) : Trolley h M :=
  { t with Ω }

structure RawCuts (P : M → Prop) (t : Trolley h M) : Prop where
  S : Tinted P (fun Ω => (cart t Ω).hull.S)
  T (q) : t.HotY q → Tinted P (fun Ω => (cart t Ω).hull.T q)

structure RackCuts (P : M → Prop) (t : Trolley h M) : Prop where
  S : Tinted P (fun Ω => (cart t Ω).rack.S)
  T (q) : t.HotY q → Tinted P (fun Ω => (cart t Ω).rack.T q)

end Banco
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
