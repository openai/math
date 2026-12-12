module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ComparisonDiagram
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ComparisonGauge
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Dual

/-!
# InductionSystem for the generation argument

ThermalInput, thought of as primitive systems that can be measured properly.
`LReal`: generated realizations of flags over the Laurent series field.
`CReal`: generated center realizations of flags over the ground field.
Both on a snapshot and with a gauge.
`LR`, `CR`: versions where we forget the gauge.
`Rules` should hold, with the consequence `LReal` is closed under tensor,
dual, includes the unit.

Based on §§G6,L8 of the target manuscript with simplifications including
the gauge flexibility.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

open Function PeriodBounds.MarkedSystems.FormalFlags
open scoped LaurentSeries

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {p : V → Prop} {R : Diagram}

structure InductionSystem (R : Diagram) {V : Type} [Field V] (p : V → Prop) where
  ThermalInput {i : Type} [DecidableEq i] [Fintype i] :
    ComparisonFamily R i → ModuleFlag R.K⸨X⸩ i → (R.Pick → GL i V) → Prop

namespace InductionSystem

variable (C : InductionSystem R p)
variable {i j : Type}
variable [Fintype i] [DecidableEq i]
variable [Fintype j] [DecidableEq j]

structure Rules : Prop where
  good {i : Type} [DecidableEq i] [Fintype i] {X : ComparisonFamily R i} {F D} (h : C.ThermalInput X F D) : F.Good
  unit : C.ThermalInput (ComparisonFamily.unit R) (ModuleFlag.jump 0) 1
  tensor {i : Type} [DecidableEq i] [Fintype i] {j : Type} [DecidableEq j] [Fintype j]
      {X : ComparisonFamily R i} {Y : ComparisonFamily R j} {F G D E}
      (h : C.ThermalInput X F D) (h' : C.ThermalInput Y G E) :
      C.ThermalInput (X.tensor Y) (F.tensor G) (fun t => glTens (D t,E t))
  dual {i : Type} [DecidableEq i] [Fintype i] {X : ComparisonFamily R i} {F D}
      (h : C.ThermalInput X F D) :
      C.ThermalInput X.dual (FlagGeneration.dualF F) (fun t => glDual (D t))

inductive LReal : {i : Type} → [DecidableEq i] → [Fintype i] →
    ComparisonFamily R i → ModuleFlag R.K⸨X⸩ i → (R.Pick → GL i V) → Prop
  | fuel {i : Type} [DecidableEq i] [Fintype i] {X : ComparisonFamily R i} {F D}
      (h : C.ThermalInput X F D) : LReal X F D
  | plus {i : Type} [DecidableEq i] [Fintype i] {j : Type} [DecidableEq j] [Fintype j]
      {X : ComparisonFamily R i} {Y : ComparisonFamily R j} {F G D E}
      (h : LReal X F D) (h' : LReal Y G E) :
      LReal (X.sum Y) (F.plus G) (fun t => glSum (D t,E t))
  | map {i : Type} [DecidableEq i] [Fintype i] {j : Type} [DecidableEq j] [Fintype j]
      {X : ComparisonFamily R i} {Y : ComparisonFamily R j} {f F D E}
      (h : LReal X F D) (hf : X.GoodMap Y f) (hs : Surjective f.mulVec)
      (cost : ∀ t, Descend p (D t) (E t) ((X.rat Y f t).map (Rat.castHom V))) :
      LReal Y (F.map (castL f)) E
  | comap {i : Type} [DecidableEq i] [Fintype i] {j : Type} [DecidableEq j] [Fintype j]
      {X : ComparisonFamily R i} {Y : ComparisonFamily R j} {f G D E}
      (h : LReal Y G E) (hf : X.GoodMap Y f) (hi : Injective f.mulVec)
      (cost : ∀ t, Inherit p (D t) (E t) ((X.rat Y f t).map (Rat.castHom V))) :
      LReal X (G.comap (castL f)) D

def LR (X : ComparisonFamily R i) (F : ModuleFlag R.K⸨X⸩ i) : Prop :=
  ∃ D, C.LReal X F D

inductive CReal : {i : Type} → [DecidableEq i] → [Fintype i] →
    ComparisonFamily R i → ModuleFlag R.K i → (R.Pick → GL i V) → Prop
  | sp {i : Type} [DecidableEq i] [Fintype i] {X : ComparisonFamily R i} {F D}
      (h : C.LReal X F D) (hs : X.Still) : CReal X F.sp D
  | plus {i : Type} [DecidableEq i] [Fintype i] {j : Type} [DecidableEq j] [Fintype j]
      {X : ComparisonFamily R i} {Y : ComparisonFamily R j} {F G D E}
      (h : CReal X F D) (h' : CReal Y G E) :
      CReal (X.sum Y) (F.plus G) (fun t => glSum (D t,E t))
  | map {i : Type} [DecidableEq i] [Fintype i] {j : Type} [DecidableEq j] [Fintype j]
      {X : ComparisonFamily R i} {Y : ComparisonFamily R j} {f F D E}
      (h : CReal X F D) (hf : X.GoodMap Y f) (hs : Surjective f.mulVec)
      (cost : ∀ t, Descend p (D t) (E t) ((X.rat Y f t).map (Rat.castHom V))) :
      CReal Y (F.map f) E
  | comap {i : Type} [DecidableEq i] [Fintype i] {j : Type} [DecidableEq j] [Fintype j]
      {X : ComparisonFamily R i} {Y : ComparisonFamily R j} {f G D E}
      (h : CReal Y G E) (hf : X.GoodMap Y f) (hi : Injective f.mulVec)
      (cost : ∀ t, Inherit p (D t) (E t) ((X.rat Y f t).map (Rat.castHom V))) :
      CReal X (G.comap f) D

def CR (X : ComparisonFamily R i) (F : ModuleFlag R.K i) : Prop :=
  ∃ D, C.CReal X F D

end InductionSystem
end OAI.AlgebraicGeometry.ZilberPink.Availability
