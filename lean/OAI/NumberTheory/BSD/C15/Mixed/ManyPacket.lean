module

public import OAI.NumberTheory.BSD.C15.Mixed.Packet
public import OAI.NumberTheory.BSD.C15.Pencil.RectDefs
import OAI.NumberTheory.BSD.C15.Pencil.Rect

/-!
# Packets on cylinders

Mixed packets on a product are cylinders when the row is supported on
one of the components. Binary case using `rect`; see `Many.lean` for n-ary.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Mixed.Bank

variable {X : Case} {S : ArithSys} (F : Bank X S)
variable {s t r : Shape} {v : MarkRow}
variable [SplitAPI] [MulAPI] [Horiz.OKAPI] [Horiz.TorsAPI]

public lemma rect_j_left (h : s.Join t r) (hv : Horiz.WallRow s.z .E v) (P) (k) :
    F.rect s t r (F.j s v P k) ⊤ = F.j r v P k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [F.j_neg hk, F.j_neg hk, F.rect_bot_left]
  · rw [F.j_eq hk, F.j_eq hk]
    have hw := hv.smul h.left.unif_z.2 k
    have h' := h.dec_left (hw.mono s.sub_z)
    exact (F.dker_eq_rect_left h' h (F.split_short_left h' h (.dec h.left hw) hv hk)).symm

public lemma rect_j_right (h : s.Join t r) (hv : Horiz.WallRow t.z .E v) (P) (k) :
    F.rect s t r ⊤ (F.j t v P k) = F.j r v P k := by
  rw [F.rect_comm h]
  exact F.rect_j_left h.symm hv P k

public lemma rect_J_left (h : s.Join t r) (hv : Horiz.WallRow s.z .E v) (P) (k) :
    F.rect s t r (F.J s v P k) ⊤ = F.J r v P k := by
  simp only [J_def, F.rect_iSup_left h, F.rect_j_left h hv]

public lemma rect_J_right (h : s.Join t r) (hv : Horiz.WallRow t.z .E v) (P) (k) :
    F.rect s t r ⊤ (F.J t v P k) = F.J r v P k := by
  rw [F.rect_comm h]
  exact F.rect_J_left h.symm hv P k

end OAI.NumberTheory.BSD.Mixed.Bank
