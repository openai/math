module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Panorama
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.InkSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.FleetInk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Sum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over

/-!
# Supported panorama

The arithmetic support for the enlarged seats and the widened entries
of the raw long-window pivot. Also their realization in the complex
supported entire category. The support check for each widened
entry is `entry_ink`. These entries form the matrix `vista`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore OpenPort P3.Vol Rope

namespace Invariant

variable {C : Context} {x y : Ribbon} (hx : x.Valid C) (hy : y.Valid C)

theorem ribbon_frame_over (U : Primary) (q) :
    ((hx.calm U).frame q).Over (block C) :=
  (Ribbon.Valid.frame_over (C := C) (r := x.prim U q)
    (hx.tag _)).mono (C.inBlock_mono hx.subset)

variable (S : Finset Nat.Primes)

theorem ribbon_move_ink {U V : Primary} (f : hx.calm U ⟶ hy.calm V)
    (h : (f.app 0).Over (block C)) :
    PMInk C (tag S (hx.calm U)) (tag S (hy.calm V)) (flashMap S f) :=
  PMInk.staticMap <| Ink.litMap (calm_Y_over C
    (ribbon_frame_over hx U 0) (ribbon_frame_over hy V 0) (f := f) h _ _ _)

theorem dropBack_ink {v} (r : Ribbon.Reset x y v) (U : Primary) :
    PMInk C (tag S (hy.calm U)) (tag S (hx.calm U)) (flashMap S (hx.dropBack hy r U)) :=
  ribbon_move_ink hy hx S (hx.dropBack hy r U) <|
    ((r.symm.tag _).over (hy.tag _) (hx.tag _)).mono
      (C.inBlock_mono (Set.union_subset hy.subset hx.subset))

theorem ribbon_coeff_ink {U V : Primary} (f : U ⟶ V) :
    PMInk C (tag S (hx.calm U)) (tag S (hx.calm V)) (flashMap S (hx.coeff f)) :=
  ribbon_move_ink hx hx S (hx.coeff f) <|
    (Ribbon.primary_arrow_over (A := U) (B := V) hx f.hom 0).mono (C.inBlock_mono hx.subset)

end Invariant

namespace OpenPort.Panorama

open Invariant

variable {B : Basin} {d : Port} {n : ℤ} (p : Panorama B d n)
  (U : Entries d.S)

abbrev stone (i : Center n) := tag d.S ((p.valid i).calm U.obj)

theorem stone_over (i : Center n) : selvage B.toContext (p.stone U i) :=
  selvage_Y _ _ (ribbon_frame_over (p.valid i) U.obj 0) _ _ _

abbrev midTag (i : Center n) := seatTag (d.haven B) U (p.jewel i)

abbrev smallTag (B : Basin) (d : Port) {n} (U : Entries d.S) (i : Center n) :=
  seatTag (d.cove B) U ((d.setting B).cell n i)

theorem ration_ink {U V : Entries d.S} (f : U ⟶ V) (i) :
    PMInk B.toContext (p.stone U i) (p.stone V i) (p.ration f i) :=
  ribbon_coeff_ink (p.valid i) d.S f.hom

theorem inflate_ink (i : Center n) :
    PMInk B.toContext (p.midTag U i) (p.stone U i) (p.inflate U i) :=
  dropBack_ink (p.valid i) (p.valid_start i) d.S (p.reset i).symm U.obj

theorem deflate_ink (i : Center n) :
    PMInk B.toContext (p.stone U i) (p.midTag U i) (p.deflate U i) :=
  dropBack_ink (p.valid_start i) (p.valid i) d.S (p.reset i) U.obj

private theorem expr {c : Cove B} (W : Entries c.S) {a b : c.Test}
    (e : Expr c.Step a b) :
    PMInk B.toContext (seatTag c W a) (seatTag c W b)
      (e.eval (c.pmY W).val) :=
  pmInk_expr _ (seat_over c W) (pmY_ink c W) _

theorem enter_ink (i : Center n) :
    PMInk B.toContext (smallTag B d U i) (p.midTag U i) (p.enter U i) :=
  expr (c := d.haven B) U (Expr.single (p.frill i).enter)

theorem leave_ink (i : Center n) :
    PMInk B.toContext (p.midTag U i) (smallTag B d U i) (p.leave U i) :=
  expr (c := d.haven B) U (Expr.single (p.frill i).leave)

theorem up_ink (i : Center n) :
    PMInk B.toContext (smallTag B d U i) (p.stone U i) (p.up U i) :=
  (p.enter_ink U i).comp (p.inflate_ink U i)

theorem down_ink (i : Center n) :
    PMInk B.toContext (p.stone U i) (smallTag B d U i) (p.down U i) :=
  (p.deflate_ink U i).comp (p.leave_ink U i)

theorem entry_ink (i j : Center n) :
    PMInk B.toContext (p.stone U i) (p.stone U j) (p.entry U i j) :=
  (p.down_ink U i).comp
    ((expr (c := d.cove B) U ((d.setting B).whole n i j)).comp (p.up_ink U j))

abbrev inkStone (i : Center n) := InkCat.slot (p.stone_over U i)

abbrev inkEntry (i j : Center n) : p.inkStone U i ⟶ p.inkStone U j :=
  (p.entry_ink U i j).lift (p.stone_over U i) (p.stone_over U j)

abbrev pack := DCat.sum (p.inkStone U)

/-- The widened matrix. -/
def vista : (p.pack U).obj ⟶ (p.pack U).obj :=
  (p.pack U).desc (fun i => (p.pack U).lift (p.inkEntry U i))

end OpenPort.Panorama
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
