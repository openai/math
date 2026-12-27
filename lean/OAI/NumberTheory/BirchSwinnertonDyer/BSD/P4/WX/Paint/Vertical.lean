module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint.Compose
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.High

/-!
# Vertical coherence at strict coefficient extensions
-/

public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint
open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context} {W V : WX C}
variable {P Q R P' Q' R' : Type*} [Category.{0} P] [Category.{0} Q] [Category.{0} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
  [Category.{0} P'] [Category.{0} Q'] [Category.{0} R']
  [Preadditive P'] [Preadditive Q'] [Preadditive R']

abbrev nextTxn (p : W.Paint P) (i : P ⥤ P') [i.Additive] :=
  (p.further_extend i).txn

lemma txn_extend (p : W.Paint P) (i : P ⥤ P') [i.Additive] (w ps) :
    (p.extend i).txn w ps = (p.txn w ps).chain (p.nextTxn i w ps) := by
  rw [(p.further_extend i).txn_trans,Txn.chain]
  have e : eqToIso (p.further_extend i).obs = (Obj.changeComp p.f i).symm := by
    exact congrArg Iso.symm (show (eqToIso (p.further_extend i).obs).symm = _ from by
      apply Iso.ext
      rw [Obj.changeComp_hom_eq]
      rfl)
  rw [e]


lemma rep_extend (p : W.Paint P) (i : P ⥤ P') [i.Additive]
    {w ps d a} (t : RepAt (origin W w ps) d a) :
    (p.extend i).rep t = (p.rep t).viaTxn (p.nextTxn i w ps) := by
  unfold rep
  rw [txn_extend]
  exact Txn.viaTxn_chain ..

set_option backward.isDefEq.respectTransparency false

variable {i : P ⥤ P'} [i.Additive] {j : Q ⥤ Q'} [j.Additive] {k : R ⥤ R'} [k.Additive]

namespace Along
variable {p : W.Paint P} {q : V.Paint Q} {s : W.Step V}
variable {F : P ⥤ Q} [F.Additive] {G : P' ⥤ Q'} [G.Additive]
variable (h : p.Along q s F) (sq : i ⋙ G ≅ F ⋙ j)

def extend : (p.extend i).Along (q.extend j) s G where
  iso := NatIso.ofComponents (fun a => sq.app (p.f.obj a) ≪≫ j.mapIso (h.iso.app a))
    (fun x => by
      rw [Iso.trans_hom,Iso.trans_hom,Functor.mapIso_hom,Functor.mapIso_hom]
      erw [sq.hom.naturality_assoc]
      erw [← j.map_comp, h.iso.hom.naturality, j.map_comp, Category.assoc]
      rfl)

omit [F.Additive] [G.Additive] in
lemma extend_app (a) :
    (h.extend sq).iso.app a = sq.app (p.f.obj a) ≪≫ j.mapIso (h.iso.app a) := by rfl

variable {x : W.Tray} {y : V.Tray}
variable (hx : x.Blank) (hy : y.Blank) (e : s.MatchTray x y)

lemma rep_extend {a b d} (t : RepAt x.slot d a) (t' : RepAt y.slot (s.tm d) b) :
    ((h.extend sq).txn hx hy e).repIso
      ((p.rep t).viaTxn (p.nextTxn i x.w x.ps))
      ((q.rep t').viaTxn (q.nextTxn j y.w y.ps)) =
    sq.app (p.f.obj a) ≪≫ j.mapIso ((h.txn hx hy e).repIso (p.rep t) (q.rep t')) := by
  erw [← Paint.rep_extend p i t, ← Paint.rep_extend q j t',
    h.repIso, (h.extend sq).repIso, extend_app,
    Functor.mapIso_trans, Iso.trans_assoc]
  rfl

lemma square_extend :
    (h.txn hx hy e).Square ((h.extend sq).txn hx hy e)
      (p.nextTxn i x.w x.ps) (q.nextTxn j y.w y.ps) (Obj.changeSq sq) := by
  let T := (h.extend sq).txn hx hy e
  let S := h.txn hx hy e
  let U := S.rebase (p.nextTxn i x.w x.ps) (q.nextTxn j y.w y.ps) (Obj.changeSq sq)
    T.can_transfer
  suffices T = U by
    change S.Square T _ _ _
    rw [this]
    exact Txn.square_rebase ..
  apply Txn.ext_high ((q.extend j).trayPM hy).toIsWeak s.rays
  filter_upwards [hx.pm.repr_high] with d hd
  obtain ⟨_,⟨t⟩⟩ := RepBy.exists_repBy hd
  let t' := t.viaTxn (s.slotTxnG hx hy e)
  have hu := U.rel_repIso ((p.rep t).viaTxn (p.nextTxn i x.w x.ps))
    ((q.rep t').viaTxn (q.nextTxn j y.w y.ps))
  unfold U at hu
  erw [Txn.repIso_rebase, ← h.rep_extend sq hx hy e t t'] at hu
  exact Iso.ext ((T.rel_repIso ..).inject hu)

end Along

namespace Pair
variable {L M : W.Limb} {p : L.wx.Paint P} {q : M.wx.Paint Q} {r : W.Paint R}
variable {F : BiAdd P Q R} {G : BiAdd P' Q' R'}
variable (h : Pair L M p q r F) (sq : F.Compare G i j k)

def extend : Pair L M (p.extend i) (q.extend j) (r.extend k) G where
  apart := h.apart
  cmp := {
    app a b := sq.app (p.f.obj a) (q.f.obj b) ≪≫ k.mapIso (h.cmp.app a b)
    naturality f g := by
      rw [Iso.trans_hom,Iso.trans_hom,Functor.mapIso_hom,Functor.mapIso_hom]
      erw [sq.naturality_assoc, ← k.map_comp, h.cmp.naturality,
        k.map_comp, Category.assoc]
      rfl
  }

lemma extend_app (a b) :
    (h.extend sq).cmp.app a b =
      sq.app (p.f.obj a) (q.f.obj b) ≪≫ k.mapIso (h.cmp.app a b) := by rfl

variable {x : L.wx.Tray} {y : M.wx.Tray} {z : W.Tray}
variable (w : Limb.QWeft L M (.clear _) x y z)

lemma rep_extend {a b c d e}
    (t : RepAt x.slot d a) (u : RepAt y.slot e b)
    (v : RepAt z.slot (L.joinMap M d e) c) :
    ((h.extend sq).stack w).repIso
      ((p.rep t).viaTxn (p.nextTxn i x.w x.ps))
      ((q.rep u).viaTxn (q.nextTxn j y.w y.ps))
      ((r.rep v).viaTxn (r.nextTxn k z.w z.ps)) =
    sq.app (p.f.obj a) (q.f.obj b) ≪≫
      k.mapIso ((h.stack w).repIso (p.rep t) (q.rep u) (r.rep v)) := by
  erw [← Paint.rep_extend p i t, ← Paint.rep_extend q j u, ← Paint.rep_extend r k v,
    h.repIso, (h.extend sq).repIso, extend_app, Functor.mapIso_trans, Iso.trans_assoc]
  rfl

lemma square_extend :
    (h.stack w).Square ((h.extend sq).stack w)
      (p.nextTxn i x.w x.ps) (q.nextTxn j y.w y.ps) (r.nextTxn k z.w z.ps) sq.day := by
  let T := (h.extend sq).stack w
  let S := h.stack w
  let U := S.rebase (p.nextTxn i x.w x.ps) (q.nextTxn j y.w y.ps) (r.nextTxn k z.w z.ps)
    sq.day T.can_transfer
  suffices T = U by
    change S.Square T _ _ _ _
    rw [this]
    exact Stack.square_rebase ..
  apply Stack.ext_high ((r.extend k).trayPM w.final_blank).toIsWeak
    (L.raysLeft M) (L.raysRight M)
  filter_upwards [w.left_blank.pm.repr_high] with d hd
  filter_upwards [w.right_blank.pm.repr_high] with e he
  obtain ⟨_,⟨t⟩⟩ := RepBy.exists_repBy hd
  obtain ⟨_,⟨u⟩⟩ := RepBy.exists_repBy he
  let v := t.viaStack w.stack u
  have hu := U.rel_repIso ((p.rep t).viaTxn (p.nextTxn i x.w x.ps))
    ((q.rep u).viaTxn (q.nextTxn j y.w y.ps)) ((r.rep v).viaTxn (r.nextTxn k z.w z.ps))
  unfold U at hu
  erw [Stack.repIso_rebase, ← h.rep_extend sq w t u v] at hu
  exact Iso.ext ((T.rel_repIso ..).inject hu)

end Pair
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint
