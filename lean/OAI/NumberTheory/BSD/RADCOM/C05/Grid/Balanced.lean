module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ResTest
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Laws
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Spec

/-!
# Balanced scores
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

variable {k : Kinds}

/-- A valid rational score test normalized to vanish when all faces are full. -/
structure ScoreTest.Balanced (S : ScoreTest) (s : Shape k) : Prop where
  valid : S.test.Valid s.Node
  width : s.Valid false S.A
  nonneg : 0 ≤ S.scale
  zero {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Complete] [C.HonestMeets]
      [C.Ab] [C.Linear KB] {W : Grid T C} :
    W.IsGrid s false 1 →
    (∀ ⦃F⦄, s.IsFace F → W.Full s false 1 F) →
    S.eval W 1 = 0

end OAI.NumberTheory.BSD.RADCOM.C05
