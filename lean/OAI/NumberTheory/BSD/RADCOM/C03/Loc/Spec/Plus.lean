module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.RedPlus

/-!
# Specialization on direct sums
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place.Dom
open Sheet Ob Arr

variable {W : Coh} [W.Strict] {v : W.Place} {A B : W.C.Ob} {X Y : W.G.Cut} {h : ℝ}

theorem box (a : v.Dom A X) (b : v.Dom B Y) :
    v.Dom (A ⊞ B) ((W.η.ob A).box (W.η.ob B) X Y) := by
  have d := a.bundle.plus b.bundle
  have c := (a.map d (f := A.inl B) (by wt)).sup (b.map d (f := A.inr B) (by wt))
  rw [W.η.arr_inlT, W.η.arr_inrT] at c
  exact c

theorem spec_box (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom B Y) :
    v.spec h (A ⊞ B) ((W.η.ob A).box (W.η.ob B) X Y) =
      (v.red h A).box (v.red h B) (v.spec h A X) (v.spec h B Y) := by
  have c := a.box b
  have lv : v.Live A := by wt
  have lw : v.Live B := by wt
  apply le_antisymm
  · have l := c.spec_le p
    rw [v.red_plus h lv lw] at l
    rw [le_box_iff l, ← v.redArr_fst h lv lw, ← v.redArr_snd h lv lw]
    exact ⟨c.map_spec p a (by wt) (by rw [W.η.arr_fstT, map_fst_box]; exact inf_le_left),
      c.map_spec p b (by wt) (by rw [W.η.arr_sndT, map_snd_box]; exact inf_le_left)⟩
  · rw [Ob.box, ← v.redArr_inl h lv lw, ← v.redArr_inr h lv lw]
    exact sup_le
      (a.map_spec p c (by wt) (by rw [W.η.arr_inlT]; exact le_sup_left))
      (b.map_spec p c (by wt) (by rw [W.η.arr_inrT]; exact le_sup_right))

end OAI.NumberTheory.BSD.RADCOM.Coh.Place.Dom
