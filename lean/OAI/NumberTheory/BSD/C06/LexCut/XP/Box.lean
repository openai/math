module

public import OAI.NumberTheory.BSD.C06.XP.Split
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Core
public import OAI.NumberTheory.BSD.C06.LexCut.RWidth
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.C06.XP.Stage
import OAI.NumberTheory.BSD.C06.XP.BoxOK
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.C03.Strict

/-!
# External products of cuts on widths

On split widths, the cut has the expected evaluation via the split isomorphism.

To deduce good of `x.cut X Y` use
`((x.cutOK_of_box h).subXP X Y).good` as available.
-/

public section

-- For speed on Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD
open AG

variable {E : Geo} {s₁ s₂ t : Scope}

namespace LexMod.XP₂

variable {C : Stage} [C.Tensor]
variable {F : LexMod (widthChart E s₁) C} {G : LexMod (widthChart E s₂) C}
variable {H : LexMod (widthChart E t) C}

variable (x : IsBox₂ F G H) (h : FParts₂ s₁ s₂ t)

lemma cutOK_of_box [C.TensorFlat] [LexCutXP] [XPStageAPI] (h : FParts₂ s₁ s₂ t) :
    x.CutOK := x.cutOK_of_product (h.boxOK E)

variable [stage.GradeAPI]
variable {U V W : Width} (hu : GoodWidthIn s₁ U) (hv : GoodWidthIn s₂ V) (e : W = U + V)

lemma IsCut.splitTo {x : IsBox₂ F G H}
    {X : F.Cut} {Y : G.Cut} {Z : H.Cut} (ok : x.IsCut X Y Z) :
    (x.splitTo h U V W hu hv e).hom.map (Z.eval W) = X.eval U ⊗ₛ Y.eval V :=
  ok.via ..

lemma IsCut.split {x : IsBox₂ F G H}
    {X : F.Cut} {Y : G.Cut} {Z : H.Cut} (ok : x.IsCut X Y Z) :
    (x.split h U V hu hv).hom.map (Z.eval (U + V)) = X.eval U ⊗ₛ Y.eval V :=
  ok.splitTo ..

variable [C.TensorFlat] [LexCutXP] [XPStageAPI]

lemma cut_splitTo (X : F.Cut) (Y : G.Cut) :
    (x.splitTo h U V W hu hv e).hom.map ((x.cut X Y).eval W) =
      X.eval U ⊗ₛ Y.eval V :=
  ((x.cutOK_of_box h).isCut X Y).splitTo ..

lemma cut_split (X : F.Cut) (Y : G.Cut) :
    (x.split h U V hu hv).hom.map ((x.cut X Y).eval (U + V)) =
      X.eval U ⊗ₛ Y.eval V :=
  x.cut_splitTo ..

lemma cyl_splitTo (X : F.Cut) :
    (x.splitTo h U V W hu hv e).hom.map ((x.cyl X).eval W) =
      X.eval U ⊗ₛ ⊤ :=
  x.cut_splitTo ..

lemma cyl_split (X : F.Cut) :
    (x.split h U V hu hv).hom.map ((x.cyl X).eval (U + V)) =
      X.eval U ⊗ₛ ⊤ :=
  x.cyl_splitTo ..

lemma cyl'_splitTo (Y : G.Cut) :
    (x.splitTo h U V W hu hv e).hom.map ((x.cyl' Y).eval W) =
      ⊤ ⊗ₛ Y.eval V :=
  x.cut_splitTo ..

lemma cyl'_split (Y : G.Cut) :
    (x.split h U V hu hv).hom.map ((x.cyl' Y).eval (U + V)) =
      ⊤ ⊗ₛ Y.eval V :=
  x.cyl'_splitTo ..

end LexMod.XP₂

namespace BLex.XP₂

variable {A : AC} [A.Tensor]
variable {F : BLex (widthChart E s₁) A} {G : BLex (widthChart E s₂) A}
variable {H : BLex (widthChart E t) A}

lemma rcutOK_of_box [LexCutXP] [LexMod.XPStageAPI]
    (x : IsBox₂ F G H) (h : FParts₂ s₁ s₂ t) : x.RCutOK :=
  x.rcutOK_of_product (h.boxOK E)

namespace RCutOK

variable [stage.GradeAPI]
variable {x : IsBox₂ F G H} (ok : x.RCutOK) (h : FParts₂ s₁ s₂ t)
variable {U V W : Width} (hu : GoodWidthIn s₁ U) (hv : GoodWidthIn s₂ V)

lemma cut_splitTo (e : W = U + V) (X : F.RCut) (Y : G.RCut) :
    (x.gen.splitTo h U V W hu hv e).hom.map ((ok.cut X Y).eval W) =
      X.eval U ⊗ₛ Y.eval V :=
  (ok.gen.isCut _ _).splitTo ..

lemma cut_split (X : F.RCut) (Y : G.RCut) :
    (x.gen.split h U V hu hv).hom.map ((ok.cut X Y).eval (U + V)) =
      X.eval U ⊗ₛ Y.eval V :=
  ok.cut_splitTo ..

include h hu hv

lemma len_cut (X : F.RCut) (Y : G.RCut) :
    (ok.cut X Y).len (U + V) = X.len U * Y.len V := by
  rw [RCut.len_def, ← Obj.Hom.len_map_of_injective (x.gen.split h U V hu hv).injective,
    ok.cut_split, Obj.Cut.len_tens]
  rfl

lemma degree_cut (X : F.RCut) (Y : G.RCut) :
    (ok.cut X Y).degree (U + V) =
      X.degree U * Y.len V + X.len U * Y.degree V := by
  let e : H.eval (U + V) ≅ᵦ F.eval U ⊗ᵦ G.eval V :=
    x.via (.ofTag U) (.ofTag V) (.ofTag (U + V))
      (LexMod.XP₂.splitFrame E h U V (U + V) hu hv rfl).iso
  calc
    _ = (F.eval U ⊗ᵦ G.eval V).price
        ((x.gen.split h U V hu hv).hom.map ((ok.cut X Y).eval (U + V))) :=
      (e.price_map _).symm
    _ = _ := by
      rw [ok.cut_split]
      exact (F.eval U).price_tens _ (X.rational _) (Y.rational _)

lemma len_cyl (X : F.RCut) :
    (ok.cyl X).len (U + V) = X.len U * (G.eval V).rank := by
  rw [cyl, ok.len_cut h hu hv, RCut.len_top]
  rfl

lemma degree_cyl (X : F.RCut) :
    (ok.cyl X).degree (U + V) =
      X.degree U * (G.eval V).rank + X.len U * (G.eval V).mass := by
  rw [cyl, ok.degree_cut h hu hv, RCut.len_top, RCut.degree_top]
  rfl

lemma len_cyl' (Y : G.RCut) :
    (ok.cyl' Y).len (U + V) = (F.eval U).rank * Y.len V := by
  rw [cyl', ok.len_cut h hu hv, RCut.len_top]
  rfl

lemma degree_cyl' (Y : G.RCut) :
    (ok.cyl' Y).degree (U + V) =
      (F.eval U).mass * Y.len V + (F.eval U).rank * Y.degree V := by
  rw [cyl', ok.degree_cut h hu hv, RCut.len_top, RCut.degree_top]
  rfl

end RCutOK
end BLex.XP₂
end OAI.NumberTheory.BSD
