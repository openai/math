module

public import OAI.NumberTheory.BSD.C12.Recover.Window
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C12.Diag.Spec

import OAI.NumberTheory.BSD.C12.Recover.Publish
import OAI.NumberTheory.BSD.C12.Recover.Dress
import OAI.NumberTheory.BSD.C06.Decor.BLexCurry
import OAI.NumberTheory.BSD.C12.BLex.XPExistence
import OAI.NumberTheory.BSD.C12.BLex.XPMap

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C12.Recover
open AG
open RankCircuits.EC (Geo)

lemma admissible [LexCogenAPI] {A : AC} [A.Tensor] {n : ℕ} (c : Core A.G n) :
    c.Admissible where
  endMaps f g := c.xp.isMap_map c.xp c.geometry.dense f g
  exists_xp h₁ h₂ h₃ h :=
    have t := (c.xp.forms_iff_base c.lines c.lines h₁ h₂ h₃).mpr h
    ⟨t.toXP, rfl⟩

lemma publishOK [DiagramAPI] [LexCogenAPI] [LexMod.XPStageAPI]
    (E : Geo) {G : PhaseGroup} {D : Deck G} {I : Type} (s : D.Screen I) :
    PublishOK E s where
  pre {S T f} L x := by
    let p := LexChart.Pre.pull T S x
    refine ⟨⟨_, _, L.lift.pre p⟩, fun z => ⟨?_⟩⟩
    change BLex.Iso ((L.lift.pre p).turn z).toBLex ((L.lift.turn z).toBLex.pre p)
    rw [AC.Decor.Lift.turn_eq_push, AC.Decor.Lift.turn_eq_push]
    exact .refl _
  box h _ _ _ xp :=
    have d := (h.boxOK E).dense
    ⟨(xp.canXP d).xp.compare xp d⟩

public theorem windowAPI
    [DiagramAPI] [Curve.CubeAPI] [LexCogenAPI] [LexMod.XPStageAPI] :
    WindowAPI where
  exists_window E r := by
    obtain ⟨v, hv, h⟩ := r.displays (admissible r.c) r.can_dress
    exact ⟨v, hv, fun ε hε => (h ε hε).some.publish (publishOK E _)⟩

end OAI.NumberTheory.BSD.C12.Recover
