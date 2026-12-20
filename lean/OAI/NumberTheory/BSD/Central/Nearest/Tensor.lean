module
public import OAI.NumberTheory.BSD.Central.Nearest.Exact
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Cylinder rules
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Cylindrical
open Obj

variable {C D : Stage} [C.Tensor] [D.Tensor] [D.Strict]
  {F : AddFun C D} [F.Monoidal] [F.Exact]

theorem defect_top_tens (h : F.Cylindrical)
    {X Y : C.Obj} {x y : D.Obj} (l : F.Link X x) (m : F.Link Y y) (v : y.Cut) :
    (l.tens m).defect (⊤ ⊗ₛ v) = x.vol * m.defect v := by
  rw [← (l.rel_braid m).defect, map_braid_tens, h, mul_comm]

theorem of_links
    (h : ∀ X Y, ∃ (x y : D.Obj) (l : F.Link X x) (m : F.Link Y y),
      ∀ u : x.Cut, (l.tens m).defect (u ⊗ₛ ⊤) = l.defect u * y.vol) :
    F.Cylindrical := by
  intro X Y x y l m u
  obtain ⟨x', y', l', m', k⟩ := h X Y
  rw [← ((l.rel_change l').tens (m.rel_change m')).defect]
  simp [k, (m.change m').vol_eq]

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Cylindrical
