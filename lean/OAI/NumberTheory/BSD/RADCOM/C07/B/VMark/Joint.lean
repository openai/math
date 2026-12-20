module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.NMarker
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Action.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Action

/-!
# Vertical and horizontal markers together
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.VMark

/-- Allowable horizontal axes. -/
structure Room (h : Color) (y z : Finset ℕ) : Prop where
  disjoint : Disjoint y z
  color {i} : i ∈ z → OAI.NumberTheory.BSD.RADCOM.color i = h

variable {T : Tower} [T.CoreBridge] {h : Color} {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P]
  (v : VMark T h W P) (z : Finset ℕ)

/-- Together in the restriction category. The horizontal pen acts
from the right, through the action of the neutral category. -/
def joint : Pen T (W.R P) :=
  v.V.prodAct (W.nmarker T z) (W.ract P)

/-- Pen at a vertex, in particular tapes or slots. -/
abbrev vertex (i : SlotV) : Pen T W.C :=
  (v.joint z).push (W.vertex P i)

/-- The pen on the slot bundles. Split widths:
tensor product of vertical slot and horizontal literal objects. -/
abbrev slot (B : Box) (w : ℝ) : Pen T W.C :=
  v.vertex z (.slot B w)

theorem joint_supp : (v.joint z).supp = v.y ∪ z := rfl
theorem vertex_supp (i) : (v.vertex z i).supp = v.y ∪ z := rfl
theorem slot_supp (B w) : (v.slot z B w).supp = v.y ∪ z := rfl

end OAI.NumberTheory.BSD.RADCOM.VMark
