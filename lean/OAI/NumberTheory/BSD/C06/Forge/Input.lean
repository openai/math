module

public import OAI.NumberTheory.BSD.C06.Orient.RankStage
public import OAI.NumberTheory.BSD.C06.Forge.Rename
public import OAI.NumberTheory.BSD.C06.Rename.Lex
public import OAI.NumberTheory.BSD.C06.Poly.Euler
public import OAI.NumberTheory.BSD.C06.XP.BoxDefs

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Forge

open RankCircuits.EC (Geo)
open Edge LexMod

variable [AG.stage.GradeAPI]

/-- A positive diagonal single edge whose product with its renamed copy
is close to real saturation, and for the complex color bounded away
from phase saturation. The scale `s` handles unnormalized volume. -/
structure ApproxPair (E : Geo) (S : RankStage) (ε r : ℝ) (c : Color) where
  s : ℝ
  F : LexMod (widthChart E (base c).scope) S.C
  linear : F.IsLinear S.k.toScalars
  good : F.GoodPD
  G : LexMod (widthChart E (twin c).scope) S.C
  iso : (F.rename (stdEq c)).Iso G
  H : LexMod (widthChart E ((base c).scope ∪ (twin c).scope)) S.C
  xp : IsBox₂ F G H
  scores : Scores c ε r s F.volEuler H.volEuler

/-- The output of orientation, for the input to Forge. -/
def Input (E : Geo) (S : RankStage) : Prop :=
  ∃ r : ℝ, r < 1 ∧ ∀ ε : ℝ, 0 < ε → ∀ c : Color, Nonempty (ApproxPair E S ε r c)

end OAI.NumberTheory.BSD.C06.Forge
