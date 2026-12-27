module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.SpectatorRibbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.GeneratorsImpl

/-!
# Spectator comparisons for generating moves

Exteriority on plain spectators: switches, unary operations and the
Betti comparison.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon
open P2

variable {C : Context} {X Y X' Y' : Ribbon} {D D' : C.R.Rect}

/-- A switch with spectators is the exterior product of the core
switch and restriction on the spectators. -/
theorem Switch.moves (s : Switch X X') (h : More C X D Y) (h' : More C X' D' Y')
    (le : D ≤ D') (d : Disjoint (X.axes C ∪ X'.axes C) (D.live ∪ D'.live)) :
    h.Moves h' (Box.inc C.specs le) (res C X X') (res C Y Y') := by
  exact s.moves_impl h h' le d

theorem More.unary_paint (h : More C X D Y) {x y : Wrd Unit} {f} (w : Wrd.Unary x y f) :
    (h.tag x).Moves (h.tag y) (𝟙 _)
      (paint C (X.tag x) (X.tag y) f)
      (paint C (Y.tag x) (Y.tag y) f) := by
  exact h.unary_paint_impl w

theorem More.bettiOut (h : More C X D Y) (A c) :
    (h.tag _).BMoves (h.tag _) (𝟙 _)
      (bres C (X.prim A c) (X.betti A.obj))
      (bres C (Y.prim A c) (Y.betti A.obj)) := by
  exact h.bettiOut_impl A c

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
