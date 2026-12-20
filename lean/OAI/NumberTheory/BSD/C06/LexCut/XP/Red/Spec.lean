module

public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.C06.XP.BoxDefs
public import OAI.NumberTheory.BSD.FParts
public import OAI.NumberTheory.BSD.C06.LexCut.RedWidth

/-!
# Specialization under external products at tensor-flat points

If a cut specializes on the left factor, then some such pair in the product
provides XP realizations with the given restrictions on the left.
This is used for quaternionic tests.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)

class SpecBoxAPI : Prop where
  extends_two {E : Geo} {I J K : Scope} {A : AC} [A.Tensor]
    {P : A.Point} [P.D.TensorFlat]
    {F : BLex (widthChart E I) A} {G : BLex (widthChart E J) A}
    {H : BLex (widthChart E K) A}
    (b : BLex.IsBox₂ F G H) (h : FParts₂ I J K)
    {X : F.gen.Cut} {Y : (F.red P).Cut} {U V : Width}
    (hx : F.Specializes P X Y U) (hv : G.Good V) :
    ∃ X' Y', H.Specializes P X' Y' (U + V) ∧
      Nonempty (LexMod.IsBox₂ X.sub G.gen X'.sub) ∧
      Nonempty (LexMod.IsBox₂ Y.sub (G.red P) Y'.sub)

/-- Externalizing a specialization. -/
alias BLex.XP₂.specializes_ext := SpecBoxAPI.extends_two

end OAI.NumberTheory.BSD
