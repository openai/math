module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Scope
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardDefs
public import OAI.NumberTheory.Langlands.Subtotal
public import OAI.NumberTheory.Langlands.FiniteUnits
public import OAI.NumberTheory.Langlands.Uniformizer

/-!
# Picard images at the maximal subtotal and at a donor
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open GlobalLanglandsGroup FundamentalCurve

class Hushed (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    [HasPicard K] : Prop where
  small {F : Type} [Field F] [NumberField F] (g : Config F)
    {S : Finset Nat.Primes} (h : g.S₀ ⊆ S) :
    subtotal K S ≤ KF K g.i
  units {F : Type} [Field F] [NumberField F] (g : Config F)
    {S : Finset Nat.Primes} (h : g.S₀ ⊆ S) (x : KF K g.i) (hx : x.1 ∈ subtotal K S) :
    ∃ y ∈ Idele.finiteUnits g.E,
      (∀ v : FinPlace g.E, v.p ∈ S → y v.toPlace = 1) ∧
      IdeleClass.mk g.E y = picard K g.i (1, x)

variable {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [B.R.NeutralTensor]
  (T : Tower B) [HasPicard T.K]

class Hushing : Prop extends Hushed T.K where
  single {F : Type} [Field F] [NumberField F] (g : Config F) (P : PlaceTower)
    (d : Donor T.K) (h : d.p ∉ g.S₀) (k : ℤ) (x : ZF T.K g.i)
    (e : ZF.subtype T.K g.i x = d.F ^ k) :
    let v := (g.scope P d h).v.val
    ∃ a : v.Compˣ, ordInt a.val * Real.log v.q = k * d.P ∧
      IdeleClass.single v a = picard T.K g.i x

end OAI.NumberTheory.Langlands.ArithmeticShtukas
