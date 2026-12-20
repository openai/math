module
public import OAI.NumberTheory.BSD.C02.Base
public import OAI.NumberTheory.BSD.C02.Boreal.GaussianLift
public import OAI.NumberTheory.BSD.C02.Fence.Defs
public import OAI.NumberTheory.BSD.C02.Graphs.Defs
public import OAI.NumberTheory.HeckeWeil.G.Trim
public import OAI.NumberTheory.HeckeWeil.G.Testable

/-!
The ambient structure of simultaneous approximation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil G Ent

structure Orchestra (D : Sep.Schedule) (s : Ent.Scale) (F : NF) (V : Set F.Pl := Set.univ) where
  S : Stage F.wt
  trimmed : S.Trimmed
  witnessed : Witnessed S.tests S.h
  robust : Robust S
  [windowed : Windowed S.toBare]
  separates : MSeparates D S
  graphs : HasGraphs F V S
  M : Sys s F.wt
  [fullEA : M.FullEA]
  lift : GaussianLift M S

attribute [instance] Orchestra.windowed Orchestra.fullEA

end OAI.NumberTheory.BSD.C02
