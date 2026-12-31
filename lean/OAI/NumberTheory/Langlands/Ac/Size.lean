module

public import OAI.NumberTheory.Langlands.Ac
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Cardinality bounds on additive categories
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Ac

open Cardinal

universe u

/-- Bounds on the raw object and arrow types. At an infinite cardinal,
equivalently the total set of arrows has this bound. -/
structure SizeLE (C : Ac.{u}) (κ : Cardinal.{u}) : Prop where
  obj : #(C.Obj) ≤ κ
  mor (X Y : C) : #(Mor X Y) ≤ κ

/-- Bounds on a set of representatives equipped with all arrows. -/
structure EssSizeLE (C : Ac.{u}) (κ : Cardinal.{u}) : Prop where
  reps : ∃ s : Set C, #↥s ≤ κ ∧ ∀ X : C, ∃ Y ∈ s, Nonempty (IsoA X Y)
  mor (X Y : C) : #(Mor X Y) ≤ κ

end OAI.NumberTheory.Langlands.Ac
