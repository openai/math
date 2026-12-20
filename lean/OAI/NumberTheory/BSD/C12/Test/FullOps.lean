module
public import OAI.NumberTheory.BSD.C12.Diag.Full
public import OAI.NumberTheory.BSD.C12.BLex.Pre
public import OAI.NumberTheory.BSD.C12.BLex.WidthChange
public import OAI.NumberTheory.BSD.C06.Decor.Functorial

/-! Precomposition of full diagram families. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open Deck Screen

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
  {S T : LexChart}

namespace AC.Decor.Lift
variable {b : I → ℝ} {F : LexMod S s.B.G}
  (d : (s.decor f b).Lift F) [s.Orbits f]

theorem pre_turn (p : T.Pre S) (z) :
    (d.pre p).turn z = (d.turn z).pre p := by
  rw [turn_eq_push, turn_eq_push]
  rfl

theorem pre_view (p : T.Pre S) (z) :
    (d.pre p).view z = (d.view z).pre p :=
  congrArg BLex.Form.toBLex (d.pre_turn p z)

end AC.Decor.Lift

namespace Deck.Screen.Full

variable (L : s.Full S f)

@[implicit_reducible]
def pre (p : T.Pre S) : s.Full T f where
  gen := L.gen.pre p
  b := L.b
  lift := L.lift.pre p

variable [s.Orbits f]

theorem pre_turn (p : T.Pre S) (z) :
    (L.pre p).turn z = (L.turn z).pre p :=
  L.lift.pre_turn p z

theorem pre_eval (p : T.Pre S) (z) :
    (L.pre p).eval z = (L.eval z).pre p :=
  L.lift.pre_view p z

end Deck.Screen.Full

namespace Deck.Screen.Full
variable [AG.stage.GradeAPI] {E : RankCircuits.EC.Geo} {i j : Scope}
  (L : s.Full (widthChart E j) f)

@[implicit_reducible] def change (c : WidthAffine i j) : s.Full (widthChart E i) f :=
  L.pre (c.pre E)

theorem change_eval [s.Orbits f] (c : WidthAffine i j) (z) :
    (L.change c).eval z = (L.eval z).change c :=
  L.pre_eval (c.pre E) z

@[implicit_reducible] def shrink (h : i ⊆ j) : s.Full (widthChart E i) f :=
  L.change (.incl h)

theorem shrink_eval [s.Orbits f] (h : i ⊆ j) (z) :
    (L.shrink h).eval z = (L.eval z).shrink h :=
  L.change_eval (.incl h) z

end Deck.Screen.Full
end OAI.NumberTheory.BSD
