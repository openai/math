module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Outer
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Agree
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PaddedMap

/-!
# The property of being able to extend

Agreement on valid arguments suffices. May pass to a rank ultrapower.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

variable [UPTheory] {T : Tower}
variable {C : Sheet} [C.Length] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Linear KB]
variable {Y Y' : TensorWalls C} {z p : Finset ℕ}

theorem CanExtend.agree (h : CanExtend T Y z p) (h' : Y.Agree p WallDom.rat Y') :
    CanExtend T Y' z p := by
  obtain ⟨U, hU, W, h⟩ := h
  exact ⟨U, hU, W, h.agree_right (h'.map _)⟩

theorem Flatten.diag_tensorWalls {U V : Ultrafilter ℕ} (G : Flatten C U (fun _ => V))
    (Y : TensorWalls C) :
    ((Y.map (UP.diag V C)).map (UP.diag U _)).map G.F = Y.map (UP.diag G.W C) := by
  rw [TensorWalls.map_map, TensorWalls.map_map]
  exact Y.map_congr G.diag_ob G.diag_arr

variable [C.Ranked] [C.Biexact] [C.Compatible KB]

theorem CanExtend.of_up [Iteration] {V : Ultrafilter ℕ}
    (h : CanExtend T (Y.map (UP.diag V C)) z p) :
    CanExtend T Y z p := by
  obtain ⟨U, _, W, h⟩ := h
  obtain ⟨G⟩ := Iteration.exists_flatten C U (fun _ => V)
  exact ⟨G.W, G.free, W.map G.F, (G.diag_tensorWalls Y) ▸ h.map G.F G.injective⟩

end OAI.NumberTheory.BSD.RADCOM.C05
