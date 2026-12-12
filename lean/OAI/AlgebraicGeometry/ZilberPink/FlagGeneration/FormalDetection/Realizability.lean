module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.DiagramReindexing
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.FlagSystems

/-!
# Closure properties of Laurent and constant realizations
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

open Availability Function

structure RealizationClosure (R : Diagram) where
  LR {I : Type} [DecidableEq I] [Fintype I] : ComparisonFamily R I → ModuleFlag R.K⸨X⸩ I → Prop
  CR {I : Type} [DecidableEq I] [Fintype I] : ComparisonFamily R I → ModuleFlag R.K I → Prop
  lr_unit : LR (ComparisonFamily.unit R) (ModuleFlag.jump 0)
  lr_tensor {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {X : ComparisonFamily R I} {Y : ComparisonFamily R J} {F G} :
    LR X F → LR Y G → LR (X.tensor Y) (F.tensor G)
  lr_dual {I : Type} [DecidableEq I] [Fintype I] {X : ComparisonFamily R I} {F} :
    LR X F → LR X.dual (dualF F)
  lr_good {I : Type} [DecidableEq I] [Fintype I] {X : ComparisonFamily R I} {F} :
    LR X F → F.Good
  lr_plus {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {X : ComparisonFamily R I} {Y : ComparisonFamily R J} {F G} :
    LR X F → LR Y G → LR (X.sum Y) (F.plus G)
  lr_map {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {X : ComparisonFamily R I} {Y : ComparisonFamily R J} {f F} :
    X.GoodMap Y f → Surjective f.mulVec → LR X F → LR Y (F.map (castL f))
  lr_comap {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {X : ComparisonFamily R I} {Y : ComparisonFamily R J} {f G} :
    X.GoodMap Y f → Injective f.mulVec → LR Y G → LR X (G.comap (castL f))
  cr_good {I : Type} [DecidableEq I] [Fintype I] {X : ComparisonFamily R I} {F} :
    CR X F → F.Good
  cr_plus {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {X : ComparisonFamily R I} {Y : ComparisonFamily R J} {F G} :
    CR X F → CR Y G → CR (X.sum Y) (F.plus G)
  cr_map {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {X : ComparisonFamily R I} {Y : ComparisonFamily R J} {f F} :
    Y.Still → X.GoodMap Y f → Surjective f.mulVec → CR X F → CR Y (F.map f)
  cr_comap {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {X : ComparisonFamily R I} {Y : ComparisonFamily R J} {f G} :
    X.Still → X.GoodMap Y f → Injective f.mulVec → CR Y G → CR X (G.comap f)
  sp {I : Type} [DecidableEq I] [Fintype I] {X : ComparisonFamily R I} {F} :
    X.Still → LR X F → CR X F.sp

namespace RealizationClosure
variable {R : Diagram}

/-- Specializing requires trivial inertia. -/
def arena (S : RealizationClosure R) : FlagCategory R.K where
  Obj I := {X : ComparisonFamily R I // X.Still}
  unit := ⟨_, ComparisonFamily.still_unit _⟩
  sum X Y := ⟨_, X.property.sum Y.property⟩
  tensor X Y := ⟨_, X.property.tensor Y.property⟩
  dual X := ⟨_, X.property.dual⟩
  Map X Y := X.val.GoodMap Y.val
  LR X := S.LR X.val
  CR X := S.CR X.val
  map_id _ := ComparisonFamily.goodMap_id _
  map_comp := ComparisonFamily.GoodMap.comp
  map_sub := ComparisonFamily.GoodMap.sub
  map_fst _ _ := ComparisonFamily.goodMap_Fst ..
  map_snd _ _ := ComparisonFamily.goodMap_Snd ..
  map_inl _ _ := ComparisonFamily.goodMap_Inl ..
  map_inr _ _ := ComparisonFamily.goodMap_Inr ..
  map_tens _ a := a.tensor (ComparisonFamily.goodMap_id _)
  map_unitor X := by
    have e := ((ComparisonFamily.unit _).tensor X.val).goodMap_reindex (Equiv.punitProd _)
    rwa [ComparisonFamily.reindex_punitProd] at e
  map_ev _ := ComparisonFamily.goodMap_ev _
  lr_unit := S.lr_unit
  lr_tensor := S.lr_tensor
  lr_dual := S.lr_dual
  lr_good := S.lr_good
  lr_plus := S.lr_plus
  lr_map := S.lr_map
  lr_comap := S.lr_comap
  cr_good := S.cr_good
  cr_plus := S.cr_plus
  cr_map := S.cr_map (Subtype.property _)
  cr_comap := S.cr_comap (Subtype.property _)
  cr_sp := S.sp (Subtype.property _)

end RealizationClosure
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
