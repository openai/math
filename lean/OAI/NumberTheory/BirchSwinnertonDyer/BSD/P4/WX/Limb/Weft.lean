module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VectorTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeftImpl

/-!
# External comparison up to reordering

`w.stack g` is the external comparison for a Weft.
We descend the comparison to slots on a QWeft via `qslot`.

Also `Two.stack`, `PeelTray.stack`, `PeelBox.iso`, `PeelBox.vec`,
given validity/regularity.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb

open P2 Log SharedCat _root_.CategoryTheory CategoryTheory
variable {C : Context} {W : WX C} {L M : W.Limb} {g : Glass C.R}

section

variable {x : W.α → Wrd L.I} {y : W.α → Wrd M.I} {z : W.α → Wrd W.I}

/-- External comparison for a Weft. -/
noncomputable def Weft.stack (w : Weft L M x y z) (g : Glass C.R) :
    Stack (w.apart.tensorG g).day (L.joinMap M)
      (L.wx.XG g x) (M.wx.XG g y) (W.XG g z) := by
  exact w.stackImpl g

abbrev Two.stack (t : Two L M x y z) (g : Glass C.R) (hx : L.wx.Valid x) :=
  (t.weft hx).stack g

end

@[expose] section

variable (L M) in
theorem raysLeft (d : L.wx.T) :
    ((L.joinMap M).left d).Rays M.wx.rays W.rays :=
  LegTwist.joinMap_left_rays _ _ _ _ _

variable (L M) in
theorem raysRight (d : M.wx.T) :
    ((L.joinMap M).right d).Rays L.wx.rays W.rays :=
  LegTwist.joinMap_right_rays _ _ _ _ _

section
variable {x : L.wx.Tray} {y : M.wx.Tray} {z : W.Tray}

namespace QWeft
variable (w : QWeft L M g x y z)

lemma descends : (w.toWeft.stack g).Descends x.ps y.ps z.ps :=
  (w.toWeft.stack g).descends_day (L.raysLeft M) (L.raysRight M)
    w.left_blank.ambient w.right_blank.ambient w.final_blank.ambient
    w.left_blank.regular w.right_blank.regular w.final_blank.regular
    (fun p => (w.cuts p).trans List.mem_append.symm) w.left_blank.pm

/-- Descended stack on slots. -/
abbrev stack : Stack (w.apart.tensorG g).day (L.joinMap M)
    (x.slotG g) (y.slotG g) (z.slotG g) :=
  (w.toWeft.stack g).qslot w.descends

lemma natRel_π :
    (w.toWeft.stack g).NatRel w.stack (x.πG g) (y.πG g) (z.πG g) :=
  (w.toWeft.stack g).natRel_π w.descends

lemma pt_π (p : Pt (L.wx.XG g x.w)) (q : Pt (M.wx.XG g y.w)) :
    w.stack.pt (p.ap (x.πG g)) (q.ap (y.πG g)) =
      ((w.toWeft.stack g).pt p q).ap (z.πG g) :=
  (w.natRel_π.pt p q).symm

end QWeft

abbrev PeelTray.stack (t : PeelTray L M x y z)
    (hx : x.BlankG g) (hy : y.BlankG g) (hz : z.BlankG g) :=
  (t.qWeft hx hy hz).stack

end

theorem Weft.nil_stack {x : W.α → Wrd L.I} {y : W.α → Wrd M.I} {z : W.α → Wrd W.I}
    (w : Weft L M x y z) (g : Glass C.R) :
    (w.nil g).stack = w.stack g := by
  refine Stack.ext (fun d e => Iso.ext ?_)
  let S : Stack (w.apart.tensorG g).day (L.joinMap M)
        (L.wx.XG g x) (M.wx.XG g y) (W.XG g z) := (w.nil g).stack
  have h : (w.stack g).NatRel S (𝟙 _) (𝟙 _) (𝟙 _) :=
    (w.nil g).natRel_π
  simpa only [Γmap_id, NatTrans.id_app, BiAdd.map_id, Category.id_comp, Category.comp_id]
    using! h d e

namespace PeelBox
variable {x : L.wx.Box} {y : M.wx.Box} {z : W.Box} (b : PeelBox L M x y z)
variable (hx : x.BlankG g) (hy : y.BlankG g) (hz : z.BlankG g)

include b in
lemma sound (x' : x.SoundG g) (y' : y.SoundG g) (z' : z.BlankG g) :
    z.SoundG g :=
  ⟨z', b.d ▸ (b.toPeelTray.stack x'.blank y'.blank z').conc x'.conc y'.conc⟩

def iso : (b.apart.tensorG g).day.obj (x.secG g) (y.secG g) ≅ z.secG g :=
  (b.toPeelTray.stack hx hy hz).app x.d y.d ≪≫
    (Γ (z.slotG g)).mapIso (eqToIso b.d)

def vec (p : Vec (x.secG g)) (q : Vec (y.secG g)) : Vec (z.secG g) :=
  (Vec.prod (b.apart.tensorG g).day p q).ap (b.iso hx hy hz).hom

lemma pt (p : Vec (x.secG g)) (q : Vec (y.secG g)) :
    (b.toPeelTray.stack hx hy hz).pt ⟨x.d,p⟩ ⟨y.d,q⟩ =
      ⟨z.d,b.vec hx hy hz p q⟩ := by
  refine Pt.eq_of_le ⟨b.d.le, ?_⟩ b.d
  simp only [Stack.pt, Stack.vec, vec, iso, Iso.trans_hom, Vec.ap_comp]
  rfl

end PeelBox

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
