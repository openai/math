module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Sends
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.StackHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps

/-!
# Descending homogeneous compatibility through slots

The cancellation lemma for Rel applies at any QWeft: for the slot
projections are split epi on sections high up. We apply to general
paid restrictions (QSlot moves).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {L M : W.Limb} {g : Glass C.R}

namespace QWeft

variable {x x' : L.wx.Tray} {y y' : M.wx.Tray} {z z' : W.Tray}
variable (w : QWeft L M g x y z) (w' : QWeft L M g x' y' z')
variable {d : L.wx.T} {e : M.wx.T} {f : W.T}

section
variable {i : Sat (x.slotG g) (x'.slotG g) d} {j : Sat (y.slotG g) (y'.slotG g) e}
variable {k : Sat (z.slotG g) (z'.slotG g) f}

lemma rel_of_π
    (h : (w.toWeft.stack g).Rel w'.stack
      (i.prepend (x.πG g)) (j.prepend (y.πG g)) (k.prepend (z.πG g))) :
    w.stack.Rel w'.stack i j k :=
  h.of_prepend (L.raysLeft M) (L.raysRight M) w'.final_blank.pm.toIsWeak w.natRel_π
    (w.left_blank.ambient.splitEpi_high w.left_blank.regular)
    (w.right_blank.ambient.splitEpi_high w.right_blank.regular)

lemma rel_desc
    {i₀ : Sat (L.wx.XG g x.w) (L.wx.XG g x'.w) d}
    {j₀ : Sat (M.wx.XG g y.w) (M.wx.XG g y'.w) e}
    {k₀ : Sat (W.XG g z.w) (W.XG g z'.w) f}
    (h : (w.toWeft.stack g).Rel (w'.toWeft.stack g) i₀ j₀ k₀)
    (hi : i.prepend (x.πG g) = i₀.append (x'.πG g))
    (hj : j.prepend (y.πG g) = j₀.append (y'.πG g))
    (hk : k.prepend (z.πG g) = k₀.append (z'.πG g)) :
    w.stack.Rel w'.stack i j k := by
  apply w.rel_of_π
  rw [hi,hj,hk]
  exact h.append w'.natRel_π

end

private lemma move_π {ps qs : List (Cut W.T)} {u : W.α → Wrd W.I}
    (r : QSlot.Move (W.XG g u) ps qs f) :
    r.sat.prepend (QSlot.π _ _) =
      ((Sat.id _).relax r.nonneg).append (QSlot.π _ _) := by
  refine Sat.ext (fun a b h => ?_)
  rw [Sat.prepend_app,r.π_sat]
  exact ((QSlot.π _ _).naturality _).symm

lemma rel_move
    {ps qs ls}
    (u : QWeft L M g ⟨x.w,ps⟩ ⟨y.w,qs⟩ ⟨z.w,ls⟩)
    (h : w.toWeft = u.toWeft)
    (i : QSlot.Move (L.wx.XG g x.w) x.ps ps d)
    (j : QSlot.Move (M.wx.XG g y.w) y.ps qs e)
    (k : QSlot.Move (W.XG g z.w) z.ps ls f)
    (fee : Stack.Fee (L.joinMap M) (L.joinMap M) d e f) :
    w.stack.Rel u.stack i.sat j.sat k.sat := by
  refine w.rel_desc u ?_ (move_π i) (move_π j) (move_π k)
  rw [← h]
  exact (Stack.Rel.id _).relax _ _ _ fee

end QWeft

namespace PeelTray

variable {x x' : L.wx.Box} {y y' : M.wx.Box} {z z' : W.Box}

lemma rel_sends
    (b : PeelTray L M x.toTray y.toTray z.toTray)
    (b' : PeelTray L M x'.toTray y'.toTray z'.toTray)
    (hx : x.BlankG g) (hy : y.BlankG g) (hz : z.BlankG g)
    (hx' : x'.BlankG g) (hy' : y'.BlankG g) (hz' : z'.BlankG g)
    (i : x.SendsG g x') (j : y.SendsG g y') (k : z.SendsG g z')
    (fee : Stack.Fee (L.joinMap M) (L.joinMap M)
      (x'.d - x.d) (y'.d - y.d) (z'.d - z.d)) :
    (b.stack hx hy hz).Rel (b'.stack hx' hy' hz') i.sat j.sat k.sat := by
  obtain ⟨⟨u,ps⟩,d⟩ := x'
  obtain ⟨⟨v,qs⟩,e⟩ := y'
  obtain ⟨⟨w,ls⟩,f⟩ := z'
  have du : x.w = u := i.w
  have dv : y.w = v := j.w
  have dw : z.w = w := k.w
  subst u v w
  exact (b.qWeft hx hy hz).rel_move (b'.qWeft hx' hy' hz') rfl
    i.step.move j.step.move k.step.move fee

end PeelTray

namespace PeelBox

variable {x x' : L.wx.Box} {y y' : M.wx.Box} {z z' : W.Box}
variable (b : PeelBox L M x y z) (b' : PeelBox L M x' y' z')

include b b' in
lemma fee : Stack.Fee (L.joinMap M) (L.joinMap M)
    (x'.d - x.d) (y'.d - y.d) (z'.d - z.d) := by
  rw [Stack.fee_iff]
  let τ := L.joinMap M
  apply sub_le_iff_le_add'.mpr
  rw [← b.d,← b'.d,← add_assoc,← τ.add₁,← τ.add₂]
  rw [add_sub_cancel,add_sub_cancel]

variable (hx : x.BlankG g) (hy : y.BlankG g) (hz : z.BlankG g)
variable (hx' : x'.BlankG g) (hy' : y'.BlankG g) (hz' : z'.BlankG g)

@[expose] def Square
    (i : x.secG g ⟶ x'.secG g) (j : y.secG g ⟶ y'.secG g) (k : z.secG g ⟶ z'.secG g) : Prop :=
  (b.apart.tensorG g).day.map i j ≫ (b'.iso hx' hy' hz').hom =
    (b.iso hx hy hz).hom ≫ k

lemma square_of_sat
    {d e f} {i : Sat (x.slotG g) (x'.slotG g) d} {j : Sat (y.slotG g) (y'.slotG g) e}
    {k : Sat (z.slotG g) (z'.slotG g) f}
    (r : (b.toPeelTray.stack hx hy hz).Rel (b'.toPeelTray.stack hx' hy' hz') i j k)
    (a : x.d + d ≤ x'.d) (t : y.d + e ≤ y'.d) :
    b.Square b' hx hy hz hx' hy' hz'
      (i.Γ.app x.d x'.d a) (j.Γ.app y.d y'.d t)
      (k.Γ.app z.d z'.d (by rw [← b.d,← b'.d]; exact r.fee a t)) := by
  unfold Square iso
  rw [Iso.trans_hom,Iso.trans_hom,Functor.mapIso_hom,Functor.mapIso_hom]
  rw [r.comm_assoc,k.Γ.post,Category.assoc,k.Γ.pre]

lemma square_sends (i : x.SendsG g x') (j : y.SendsG g y') (k : z.SendsG g z') :
    b.Square b' hx hy hz hx' hy' hz' i.hom j.hom k.hom :=
  b.square_of_sat b' hx hy hz hx' hy' hz'
    (b.toPeelTray.rel_sends b'.toPeelTray hx hy hz hx' hy' hz' i j k (b.fee b'))
    (add_sub_cancel ..).le (add_sub_cancel ..).le

variable {b b' hx hy hz hx' hy' hz'}
variable {i : x.secG g ⟶ x'.secG g} {j : y.secG g ⟶ y'.secG g} {k : z.secG g ⟶ z'.secG g}

lemma Square.vec (s : b.Square b' hx hy hz hx' hy' hz' i j k) (v w) :
    b'.vec hx' hy' hz' (v.ap i) (w.ap j) = (b.vec hx hy hz v w).ap k := by
  unfold PeelBox.vec
  rw [← Vec.prod_ap, ← Vec.ap_comp,s,Vec.ap_comp]

end PeelBox
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
