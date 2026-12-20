module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Limit
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Generic
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.SquareBasic

/-!
# Basic coherence of R links
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
open Coh Filter

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W V : Coh} [W.Here] [V.Here]
variable {L : Limit U (fun _ => W) V}
variable {P : GoodSet} [W.RRegular P] [V.RRegular P] [L.RFRegular P]

variable {l m : (L.rf P).UPLink}

theorem Cut.gv {A b} (h : l.Cut A b) (j : SlotV) :
    (l.vertex j).g.Cut (fun i => (W.gv P j).cut (A i)) ((V.gv P j).cut b) :=
  (L.rfSquare P j).cut h

theorem vertex_ext {j : SlotV} (hj : 0 < j.scale)
    (hs : l.src = m.src) (ht : l.tgt = m.tgt)
    (e : (l.vertex j).g = (m.vertex j).g) : l = m := by
  have := V.reflects_gv P hj
  exact (L.rfSquare P j).injective_on hs ht e

theorem arr_of_gv {f g}
    (hs : ∀ᶠ i in U, f i :ₒ l.src i ⟶ m.src i)
    (ht : g :ₒ l.tgt ⟶ m.tgt)
    {j : SlotV} (hj : 0 < j.scale)
    (h : (l.vertex j).g.Arr (m.vertex j).g
      (fun i => (W.gv P j).arr (f i)) ((V.gv P j).arr g)) :
    l.Arr m f g := by
  have := V.reflects_gv P hj
  exact (L.rfSquare P j).reflect_arr hs ht h

theorem cut_of_gv {A b}
    (hs : ∀ᶠ i in U, A i ≤ (l.src i).full)
    (ht : b ≤ l.tgt.full)
    {j : SlotV} (hj : 0 < j.scale)
    (h : (l.vertex j).g.Cut (fun i => (W.gv P j).cut (A i)) ((V.gv P j).cut b)) :
    l.Cut A b := by
  have := V.reflects_gv P hj
  exact ⟨hs, ((V.gv P j).cut_inj (by wt) (l.cut_le_full A) ht).mp
    (((l.cut_self hs).gv j).unique h)⟩

@[simp] theorem vertex_zero (j : SlotV) :
    (0 : (L.rf P).UPLink).vertex j = 0 :=
  Ultra.BLink.ext (funext fun _ => (W.vertex P j).ob_zero)
    (V.vertex P j).ob_zero (L.rfSquare P j).send_zero

variable (l m)

@[simp] theorem vertex_plus (j : SlotV) :
    (l.plus m).vertex j = (l.vertex j).plus (m.vertex j) :=
  Ultra.BLink.ext (funext fun _ => (W.vertex P j).ob_plusT ..)
    ((V.vertex P j).ob_plusT ..) ((L.rfSquare P j).send_plus l m)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
