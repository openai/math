module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Sends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Listen
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Compatibility of restriction with transactions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Txn

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D]
variable [Abelian C] [Abelian D]
variable {X : Sh I T C} {F : C ⥤ D}
variable {d : T} {ps qs : List (Cut T)}

section Step
variable {A B : Type}
variable [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable {r : RayData I A T} {s : RayData J B U}

variable {τ : TMap T U} {Y : Sh J U D}
variable [F.PreservesEpimorphisms]
variable {e : U} {ps' qs' : List (Cut U)}
variable {S : Txn F τ X Y}
variable {P : Txn F τ (QSlot X ps) (QSlot Y ps')}
variable {Q : Txn F τ (QSlot X qs) (QSlot Y qs')}

omit [Finite I] [LinearOrder I] in
private lemma move_prepend (h : QSlot.Move X ps qs d) :
    h.sat.prepend (QSlot.π X ps) =
      (Sat.ofNat (QSlot.π X qs)).relax h.nonneg :=
  Sat.ext (fun a b k => h.π_sat a b k)


/-- If both slot movements exist and the second fee is no higher,
they are related via transactions descending from one between the
ambient diagrams. -/
lemma rel_qslot_move
    (rays : τ.Rays r s) (hy : s.IsWeak (QSlot Y qs'))
    (high : r.ConcentratedHigh (RΓ X)) (hp : QSlot.Regular X ps)
    (πp : S.NatRel P (QSlot.π X ps) (QSlot.π Y ps'))
    (πq : S.NatRel Q (QSlot.π X qs) (QSlot.π Y qs'))
    (h : QSlot.Move X ps qs d) (h' : QSlot.Move Y ps' qs' e)
    (fee : e ≤ τ.lin d) :
    P.Rel Q h.sat h'.sat := by
  apply rel_cancel_π rays hy high hp πp
  rw [move_prepend h,move_prepend h']
  exact πq.ofNat.relax h.nonneg h'.nonneg (fee_iff.mpr fee)

end Step

section Push
open Sh QSlot
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [Finite I] [LinearOrder I] in
/-- The movement itself changes coefficients at slot level. -/
lemma push_qslot_move (h : QSlot.Move X ps qs d) :
    QSlot.Move ((Sh.push F).obj X) ps qs d := by
  refine ⟨h.nonneg,fun p hp => Killed.of_iso ?_ (Sh.pushSlot F X qs)⟩
  intro a
  let G := ((Functor.whiskeringRight (Chart I) C D).obj F)
  change G.map (QSlot.inc (QSlot X qs) _ a) = 0
  rw [h.kills p hp a, G.map_zero]


set_option backward.isDefEq.respectTransparency false in
lemma pushSlot_qslot_move (h : QSlot.Move X ps qs d) :
    h.sat.pushSlot F = (push_qslot_move (F := F) h).sat := by
  let G := ((Functor.whiskeringRight (Chart I) C D).obj F)
  have sq (ps : List (Cut T)) (a : T) :
      G.map ((π X ps).app a) ≫ (Sh.pushSlot F X ps).hom.app a =
        (π ((Sh.push F).obj X) ps).app a :=
    NatTrans.congr_app (Sh.pushSlot_hom ..) a
  apply (Sat.pushSlot_eq ..).mpr
  apply Sat.ext
  intro a b k
  rw [Sat.append_app,Sat.prepend_app, ← cancel_epi (G.map ((π X ps).app a))]
  have e1 : (h.sat.push F).app a b k = G.map (h.sat.app a b k) := rfl
  erw [e1,← G.map_comp_assoc,h.π_sat,G.map_comp_assoc]
  have n :
      G.map ((QSlot X qs).map (homOfLE (h.le k))) ≫ (Sh.pushSlot F X qs).hom.app b =
        (Sh.pushSlot F X qs).hom.app a ≫
          (QSlot ((Sh.push F).obj X) qs).map (homOfLE (h.le k)) :=
    (Sh.pushSlot F X qs).hom.naturality _
  erw [n, ← Category.assoc, sq, ← Category.assoc (G.map _), sq,
       (push_qslot_move (F := F) h).π_sat]


lemma rel_canon_qslot_move {Y : Sh I T D} (e : (Sh.push F).obj X = Y)
    (h : QSlot.Move X ps qs d) (h' : QSlot.Move Y ps qs d) :
    (canonSlot F e ps).Rel (canonSlot F e qs) h.sat h'.sat := by
  subst Y
  rw [canonSlot_refl,canonSlot_refl]
  simpa only [pushSlot_qslot_move h] using rel_pushSlot F h.sat

end Push
end BSD.P2.Txn

namespace BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log Skip
variable {C : Context} {g : Glass C.R} {W V : WX C} {x y : W.Box}

namespace Step
variable (s : W.Step V) {x' y' : V.Box}
variable (hx : x.BlankG g) (hy : y.BlankG g) (hx' : x'.BlankG g) (hy' : y'.BlankG g)
variable (a : s.MatchBox x x') (b : s.MatchBox y y')
variable (f : x.SendsG g y) (f' : x'.SendsG g y')

/-- Restrictions are related at the saturated level. -/
lemma rel_sends :
    (s.slotTxnG hx hx' a.toMatchTray).Rel (s.slotTxnG hy hy' b.toMatchTray) f.sat f'.sat := by
  have fee : y'.d - x'.d ≤ s.tm.lin (y.d - x.d) := by
    rw [← TMap.sub_apply,b.d,a.d]
  obtain ⟨⟨w, qs⟩, d⟩ := y
  obtain ⟨⟨w', qs'⟩, d'⟩ := y'
  have e : x.w = w := f.w
  have e' : x'.w = w' := f'.w
  subst w
  subst w'
  exact Txn.rel_qslot_move s.rays hy'.pm.toIsWeak hx.ambient.conc_high hx.regular
    (s.slotTxnG_π hx hx' a.toMatchTray) (s.slotTxnG_π hy hy' b.toMatchTray)
    f.step.move f'.step.move fee


lemma skip_sends_proof :
    here f.hom ≫ₛ s.skip hy hy' b = s.skip hx hx' a ≫ₛ here f'.hom :=
  (s.rel_sends hx hy hx' hy' a b f f').comm_skip a.d b.d
    (add_sub_cancel ..).le (add_sub_cancel ..).le

end Step

namespace Box

lemma SendsG.more (h : x.SendsG g y) (k : g.Over) :
    x.SendsG (g.trans k) y :=
  ⟨h.w, by rw [W.XG_trans]; exact Txn.push_qslot_move h.step.move⟩

lemma SendsG.push (h : x.Sends y) (g : Glass C.R) : x.SendsG g y :=
  h.more g

lemma rel_sends (k : g.Over) (f : x.SendsG g y) :
    (x.moreSlot g k).Rel (y.moreSlot g k) f.sat (f.more k).sat := by
  obtain ⟨⟨w, qs⟩, d⟩ := y
  have e : x.w = w := f.w
  subst w
  exact Txn.rel_canon_qslot_move (W.XG_trans ..).symm
    f.step.move (f.more k).step.move

lemma skip_sends_proof (k : g.Over) (f : x.SendsG g y) :
    here f.hom ≫ₛ y.skip g k = x.skip g k ≫ₛ here (f.more k).hom := by
  rw [skip_def,skip_def]
  exact (rel_sends k f).comm_skip rfl rfl (add_sub_cancel ..).le (add_sub_cancel ..).le

end Box
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
