module

public import OAI.NumberTheory.BSD.Central.Deck.Core
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear

/-!
Stories. Think of the source stage `M` as an old neutral stage; useful
for importing test categories and then maintaining a splitting extension
property for pair cocycles in the target neutral stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Deck

open ShaFiniteness Stage

variable {G : PhaseGroup} (D : Deck G)

/-- A neutral stage M over the deck. -/
structure Story where
  M : Stage
  [full : M.Full]
  [bounded : M.Bounded]
  [tensor : M.Tensor]
  [flat : M.TensorFlat]
  [tensorVol : M.TensorVol]
  kM : M.KLin Kalg
  all_vol (r : ℝ) : 0 < r → ∃ X : M.Obj, X.vol = r

  old : AddFun M D.A.N
  [exact_old : old.Exact]
  [monoidal_old : old.Monoidal]
  [vol_old : old.Vol]
  linear_old : old.Linear kM.toScalars D.k.N.toScalars

namespace Story

attribute [instance] full bounded tensor flat tensorVol exact_old monoidal_old vol_old

variable {D}

instance (b : D.Story) : b.M.Rational :=
  ⟨⟨b.kM.toScalars.restrict (algebraMap ℚ Kalg)⟩⟩

end Story
end OAI.NumberTheory.BSD.Deck
