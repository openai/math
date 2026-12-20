module
public import OAI.NumberTheory.BSD.C12.BLex.WidthMove
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
import OAI.NumberTheory.BSD.C12.BLex.XPExistence
public import OAI.NumberTheory.BSD.C12.Test.Degree
public import OAI.NumberTheory.BSD.C12.Test.Regular
public import OAI.NumberTheory.BSD.C12.BLex.Tensor

/-! Bundle regularity. -/

public noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.BLex

variable {E : Geo} {A : AC} [A.Tensor]
  {k : A.KLin Kalg} {s t u : Scope} {F F' : BLex (widthChart E s) A}
  {G : BLex (widthChart E t) A} {H : BLex (widthChart E u) A}

theorem regular_over : F.Regular k ↔ F.over.Regular k.C :=
  ⟨fun h => ⟨h.linear.over,h.hasGood.over⟩, fun h => ⟨h.linear,h.hasGood⟩⟩

theorem Regular.over (h : F.Regular k) : F.over.Regular k.C :=
  regular_over.mp h

theorem Regular.gen (h : F.Regular k) : F.gen.Regular k.G :=
  ⟨h.linear.gen,h.hasGood.gen⟩

theorem Iso.regular (e : F.Iso F') (h : F.Regular k) : F'.Regular k :=
  regular_over.mpr (e.over.regular h.over)

theorem Regular.iso (h : F.Regular k) (e : F.Iso F') : F'.Regular k :=
  e.regular h

theorem Regular.tensLeft (h : F.Regular k) (B : A.Bundle) :
    (F.tensLeft B).Regular k :=
  regular_over.mpr (h.over.tensLeft B.obj)

theorem Regular.tensRight (h : F.Regular k) (B : A.Bundle) :
    (F.tensRight B).Regular k :=
  regular_over.mpr (h.over.tensRight B.obj)

section

variable {c : WidthAffine t s} {W : Width}

theorem ChangeGood.regular (ch : F.ChangeGood c W) (lin : F.IsLinear k) :
    F.Regular k :=
  regular_over.mpr (ch.over.regular lin.over)

variable [AG.stage.GradeAPI]

theorem ChangeGood.change_regular (ch : F.ChangeGood c W) (lin : F.IsLinear k) :
    (F.change c).Regular k :=
  regular_over.mpr (ch.over.change_regular lin.over)

theorem Regular.change (h : F.Regular k) (ch : F.ChangeGood c W) :
    (F.change c).Regular k :=
  ch.change_regular h.linear

theorem Regular.shift (h : F.Regular k) (hw : GoodWidthIn s W) :
    (F.shift hw).Regular k :=
  regular_over.mpr (h.over.shift hw)

end

section
variable [AG.stage.GradeAPI] [LexMod.XPAPI] [LexMod.XPStageAPI]

theorem XP₂.regular (x : IsBox₂ F G H) (p : FParts₂ s t u)
    (hF : F.Regular k) (hG : G.Regular k) :
    H.Regular k :=
  regular_over.mpr (x.over.regular p hF.over hG.over)

end

variable [LexCogenAPI] [LexMod.XPAPI] [LexMod.XPStageAPI]

theorem Regular.canBox (hF : F.Regular k) (hG : G.Regular k) (p : FParts₂ s t u) :
    CanBox₂ u F G :=
  p.canBBox k hF.linear hG.linear

abbrev Regular.isBox (hF : F.Regular k) (hG : G.Regular k) (p : FParts₂ s t u) :
    IsBox₂ F G (F.box u G) :=
  (hF.canBox hG p).isBox

variable [AG.stage.GradeAPI]

theorem Regular.box (hF : F.Regular k) (hG : G.Regular k) (p : FParts₂ s t u) :
    (F.box u G).Regular k :=
  (hF.isBox hG p).regular p hF hG

end OAI.NumberTheory.BSD.BLex
