module
public import OAI.NumberTheory.BSD.C03.Slope.TiltBasic
import OAI.NumberTheory.BSD.C03.Slope.DiamondCall

/-! Lexicographic form of cell convolution. -/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.Rect

open HeckeWeil.AR

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  {R : Rect L M P} {D : Degree L} {E : Degree M} {F : Degree P}
  {a x : L} {b y : M}

namespace Grid

variable {T : Sort*} (g : R.Grid D E F)
    (hx : a ≤ x) (hy : b ≤ y)
    (ra : D.reg a) (rx : D.reg x) (rb : E.reg b) (ry : E.reg y)
    {v : P → P → T}
    (move : ∀ u t, F.Diamond u t → v (u ⊓ t) u = v t (u ⊔ t))

include g hx hy ra rx rb ry move

/-- Transpose to any position between corner and cross. -/
theorem position_move {z : P} (rz : F.reg z) (lo : R.corner a x b y ≤ z) (hi : z ≤ R.cross a b) :
    v z (R.box x y ⊔ z) = v (R.corner a x b y) (R.box x y) := by
  rw [R.corner_eq_inf hx hy] at lo
  have gem := (g.diamondCrossBox hx hy ra rx rb ry).symm.shrink_right rz lo hi
  have meet : R.corner a x b y = R.box x y ⊓ z := by
    rw [R.corner_eq_inf hx hy]
    exact (le_inf inf_le_left lo).antisymm (inf_le_inf le_rfl hi)
  rw [meet]
  exact (move _ _ gem).symm

theorem lex_move :
    v (R.corner a x b ⊤) (R.corner a x y ⊤) = v (R.corner a x b y) (R.box x y) := by
  have e : R.corner a x y ⊤ = R.box x y ⊔ R.corner a x b ⊤ := by
    rw [corner, corner, sup_left_comm (R.box x y), sup_eq_left.mpr (R.box_mono le_rfl hy)]
  rw [e]
  exact g.position_move hx hy ra rx rb ry move (g.reg_corner ra rx rb E.reg_top)
    (R.corner_mono le_rfl le_rfl le_rfl le_top) (R.corner_le_cross ..)

end Grid

theorem CellConv.lex_cell (h : R.CellConv D E F) (g : R.Grid D E F)
    (hx : a ≤ x) (hy : b ≤ y)
    (ra : D.reg a) (rx : D.reg x) (rb : E.reg b) (ry : E.reg y) :
    F.lawBetween (R.corner a x b ⊤) (R.corner a x y ⊤) =
      D.lawBetween a x * E.lawBetween b y := by
  rw [← h hx hy ra rx rb ry]
  exact g.lex_move hx hy ra rx rb ry
    (fun _ _ gem => F.lawBetween_congr (funext gem.call))

end OAI.NumberTheory.BSD.Rect
