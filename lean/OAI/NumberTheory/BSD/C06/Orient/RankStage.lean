module

public import OAI.NumberTheory.BSD.Base
public import OAI.NumberTheory.BSD.Cat.Link
public import OAI.NumberTheory.BSD.Cat.Mat.KLin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06

open ShaFiniteness Stage

structure RankStage where
  C : Stage
  [full : C.Full]
  [tensor : C.Tensor]
  [flat : C.TensorFlat]
  [vol : C.TensorVol]
  k : C.KLin Kalg
  realize (r : ℝ) (hr : 0 < r) : ∃ x : C.Obj, x.vol = r

namespace RankStage

attribute [instance] full tensor flat vol

instance (S : RankStage) : S.C.Rational :=
  ⟨⟨S.k.toScalars.restrict (algebraMap ℚ Kalg)⟩⟩

structure Map (S T : RankStage) where
  F : AddFun S.C T.C
  [exact : F.Exact]
  [vol : F.Vol]
  [monoidal : F.Monoidal]
  linear : F.Linear S.k.toScalars T.k.toScalars

attribute [instance] Map.exact Map.vol Map.monoidal

end RankStage
end OAI.NumberTheory.BSD.C06
