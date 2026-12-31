module

public import OAI.NumberTheory.Langlands.Ac.Size
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Cardinality bounds for arithmetic categories
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Cardinal

/-- Count raw objects and arrows. -/
structure SizeLE (R : Arith) (κ : Cardinal.{0}) : Prop where
  c : R.C.SizeLE κ
  g : R.G.SizeLE κ

/-- Count only representatives, and all arrows between them. -/
structure EssSizeLE (R : Arith) (κ : Cardinal.{0}) : Prop where
  c : R.C.EssSizeLE κ
  g : R.G.EssSizeLE κ

/-- Size-bound cardinal hypotheses in Def. `amb:ec`. -/
structure LargeCard (Λ : Cardinal.{0}) : Prop where
  strongLimit : Λ.IsStrongLimit
  cof_gt : 𝔠 < Λ.ord.cof

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
