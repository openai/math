module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Rinse

/-!
# Mask receipts certifying no hidden cash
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

open scoped Ac

/-- Mask accounting at a single trolley. The only receipt data
needed here are joint cash Assembly, and negligible masks. -/
structure QuietMask (void : M → Prop) (t : Trolley h M) : Prop where
  complete : LengthComplete (coeff x U m).C
  funds v p q : t.HotX v p → t.HotY q →
    ∃ μ, Assembly t.Ω (t.recipe.k (t.label v p q) (t.joint v p q)) μ
      (due x U m t.recipe t.Ω (t.label v p q) (t.joint v p q)).cash ∧
      ∀ d, d ≤ t.Ω → void d → μ d ≤ 0

/-- Voids below unneeded masks. -/
def Skirt (void P : M → Prop) :=
  ∀ Ω, P Ω → ∀ d ≤ Ω, ¬ P d → ∀ c ≤ d, void c

end Banco
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
