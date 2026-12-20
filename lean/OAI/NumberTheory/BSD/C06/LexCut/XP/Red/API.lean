module

public import OAI.NumberTheory.BSD.C12.BLex.Split
public import OAI.NumberTheory.BSD.C06.LexCut.RedWidth
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs

/-!
# Cylinders after reduction

For exterior products, a cut in the reduction of one factor gives a cut in
the reduction of the exterior product. On split widths good for the ambients,
it evaluates to the cylinder (evaluation of input cut tensored with the full
spectator, transported by comparison isos and reduced split). Moreover where
the input cut is good, so is this cut.

This statement applies to arbitrary cuts in reduction, not
only those coming from specialization. There is no tensor-flatness assumption.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage AG
open RankCircuits.EC (Geo)

section

variable [stage.GradeAPI]
variable {A : AC} [A.Tensor] {E : Geo} {I J K : Scope}
variable {F : BLex (widthChart E I) A} {G : BLex (widthChart E J) A}
  {H : BLex (widthChart E K) A}

/-- Pointwise specialization of the split isomorphism. -/
abbrev BLex.XP₂.pointSplit (b : BLex.IsBox₂ F G H)
    (P : A.Point) (h : FParts₂ I J K)
    (U V : Width) (hu : GoodWidthIn I U) (hv : GoodWidthIn J V) :
    P.obj (H.eval (U+V)) ≅ₒ P.obj (F.eval U) ⊗ₒ P.obj (G.eval V) :=
  (P.mapIso (b.split h U V hu hv)).trans (P.tensIso ..)

end

class RedCylAPI : Prop where
  left [stage.GradeAPI] {A : AC} [A.Tensor] {E : Geo} {I J K : Scope}
    {F : BLex (widthChart E I) A} {G : BLex (widthChart E J) A}
    {H : BLex (widthChart E K) A}
    (b : BLex.IsBox₂ F G H) (P : A.Point)
    (X : (F.red P).Cut) (h : FParts₂ I J K) :
    ∃ Y : (H.red P).Cut, ∀ {U V : Width} (hu : F.Good U) (hv : G.Good V),
      (X.Good U → Y.Good (U+V)) ∧
      (b.pointSplit P h U V hu.valid hv.valid).hom.map
        ((H.compareEval P (U+V)).comap (Y.eval (U+V))) =
          (F.compareEval P U).comap (X.eval U) ⊗ₛ ⊤
  right [stage.GradeAPI] {A : AC} [A.Tensor] {E : Geo} {I J K : Scope}
    {F : BLex (widthChart E I) A} {G : BLex (widthChart E J) A}
    {H : BLex (widthChart E K) A}
    (b : BLex.IsBox₂ F G H) (P : A.Point)
    (X : (G.red P).Cut) (h : FParts₂ I J K) :
    ∃ Y : (H.red P).Cut, ∀ {U V : Width} (hu : F.Good U) (hv : G.Good V),
      (X.Good V → Y.Good (U+V)) ∧
      (b.pointSplit P h U V hu.valid hv.valid).hom.map
        ((H.compareEval P (U+V)).comap (Y.eval (U+V))) =
          ⊤ ⊗ₛ (G.compareEval P V).comap (X.eval V)

alias BLex.XP₂.exists_redCyl := RedCylAPI.left
alias BLex.XP₂.exists_redCyl' := RedCylAPI.right

end OAI.NumberTheory.BSD
