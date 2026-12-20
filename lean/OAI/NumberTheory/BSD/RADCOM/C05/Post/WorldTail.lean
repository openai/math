module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldGood
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Tail
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Restrict
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeBasic

/-!
# The world as a system for trailing axes

A good world supplies the `Tail` conditions for grid extraction and
volume coupling. Both in the real and rational versions this involves
restriction to faces of rational thickness.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.World

variable {T : Tower} {C : Sheet} (W : World T C) (rw : Bool) {s : Finset ℕ}

/-- Compare all-face grid domain with world domain. -/
theorem all_coord_le : (W.k.coord s).all rw ≤ W.dom s where
  toSubdom := by
    change (W.k.coord s).wall rw ≤ W.k.dom s true
    rw [← W.k.wall_coord]
    exact (W.k.coord s).wall_le_real rw
  allows := Shape.Allows.coord
  node := by
    intro F hf
    refine ⟨?_, hf.pos, hf.rank⟩
    intro p hp
    exact Kinds.step_coord.mp (Shape.Step.real (hf.step hp))

/-- Compare grid domain with world domain. -/
theorem dom_coord_le : (W.k.coord s).dom rw ≤ W.dom s where
  toSubdom := (W.all_coord_le rw).toSubdom
  allows := (W.all_coord_le rw).allows
  node h := (W.all_coord_le rw).node h.face

theorem coord_at (hs : W.Has s) {F : Face} {A}
    (hf : (W.k.coord s).IsFace F) (ha : (W.k.coord s).Valid rw A) :
    W.At s F A :=
  ⟨hs, (W.all_coord_le rw).node hf, (W.all_coord_le rw).valid ha⟩

variable [C.Tensor] [C.Linear KB] [C.Length] [W.Good]

theorem isGrid (hs : W.Has s) :
    (W.grid s).IsGrid (W.k.coord s) rw 1 where
  toRegular := (W.regular hs).restrict (W.dom_coord_le rw)
  cuts := (W.cuts hs).restrict (W.dom_coord_le rw)
  rk hf ha := (W.rk (W.coord_at rw hs hf.face ha)).trans (one_mul _).symm

/-- A good world can be used for trailing axes. -/
theorem tail (hs : W.Has s) : W.toPadGrid.Tail W.k rw s where
  isGrid ht := W.isGrid rw (hs.subset ht)
  split := by
    constructor
    · intro a b F A ha hb hd
      rw [zero_add]
      intro hf hA
      exact (W.action.left (W.coord_at rw (hs.subset ha) hf.face hA) (hs.subset hb) hd).restrict
        (W.dom_coord_le rw)
    · intro a b G B ha hb hd hg hB
      rw [zero_add]
      exact (W.action.right (hs.subset ha) (W.coord_at rw (hs.subset hb) hg.face hB) hd).restrict
        (W.dom_coord_le rw)
    · intro a b c F G H A B D ha hb hc hab hac hbc
      rw [zero_add]
      intro hf hg hh hA hB hD
      exact W.action.assoc (W.coord_at rw (hs.subset ha) hf.face hA)
        (W.coord_at rw (hs.subset hb) hg.face hB)
        (W.coord_at rw (hs.subset hc) hh.face hD) hab hac hbc

end OAI.NumberTheory.BSD.RADCOM.C05.World
