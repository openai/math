module

public import OAI.NumberTheory.Langlands.IntegerDb
public import OAI.NumberTheory.Langlands.BUP.IntegralMatch.Bend.IntegerUltra

/-!
# Bounded ultraproducts of Db

Canonical "coefficient" category used e.g. to realize windows or rank
steps, with abelian category of step objects as its heart. This API
requires `Db.Law` for the price and hence the category.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Db

open _root_.CategoryTheory

variable [Law]
  {I : Type} (U : UFrame I) (A : I → Ac.{0})
  [∀ i, QLinear (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]

/-- Run of component prices. -/
abbrev run : BUP.Prices (fun i => Db (A i)) :=
  fun i => price (A i)

/-- BUP of Db. -/
abbrev step := BUP.now U _ (run A)

theorem step_match : (step U A).IntegralMatch (run A) :=
  ⟨BUP.matches_now _ _ _, fun i => integral (A i)⟩

abbrev stepPrice := (step_match U A).price

@[instance_reducible]
def stepBend : (step_match U A).Bend A where
  f i := unit (A i)
  scales i := unit_scales (A i)

variable [U.CI] [BUP.Law]

lemma step_integral : (stepPrice U A).IsIntegral := (step_match U A).z_price
lemma step_complete : (stepPrice U A).Complete :=
  (step_match U A).toMatches.complete

lemma step_split (s : ∀ i, (price (A i)).OrthoSplit) : (stepPrice U A).OrthoSplit :=
  (step_match U A).split s

variable [Serre.Available.{0}]

/-- Canonical equivalence from step abelian category. -/
abbrev stepUnit : AF (U.ranked A).cat ((stepPrice U A).heart (-1/2)) :=
  (stepBend U A).bridge

lemma step_equiv : (stepUnit U A).IsEquiv :=
  (stepBend U A).bridge_equiv fun i => unit_equiv (A i)

lemma step_scales :
    letI := (step_integral U A).iMeasured
    (stepUnit U A).Scales 1 :=
  (stepBend U A).bridge_scales

end OAI.NumberTheory.Langlands.DG.Db
