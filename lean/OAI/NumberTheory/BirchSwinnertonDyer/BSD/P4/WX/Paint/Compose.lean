module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot

/-!
# Paint along window steps and splits
-/

public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2

variable {C : Context} {W V : WX C}
variable {P Q R : Type*} [Category.{0} P] [Category.{0} Q] [Category.{0} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]

/-- Representative of sections after changing coefficients. -/
abbrev rep (p : W.Paint P) {w : W.α → Wrd W.I} {ps : List (Cut W.T)} {d : W.T} {a : W.vp}
    (t : RepAt (origin W w ps) d a) : RepAt (p.slot w ps) d (p.f.obj a) :=
  t.viaTxn (p.txn w ps)

lemma send_push (p : W.Paint P) {w y : W.α → Wrd W.I} {ps qs : List (Cut W.T)}
    {d e c : W.T} {a b : W.vp}
    (t : RepAt (origin W w ps) d a) (t' : RepAt (origin W y qs) e b)
    (f : Sat (origin W w ps) (origin W y qs) c) (h : d + c ≤ e) :
    (p.rep t).send (p.rep t') ((p.push f).Γ.app d e h) =
      p.f.map (t.send t' (f.Γ.app d e h)) :=
  Txn.viaTxn_send _ _ _ _ ((p.rel f).comm d e h)

/-- Comparison of coefficients along a window step. -/
structure Along (p : W.Paint P) (q : V.Paint Q) (s : W.Step V) (F : P ⥤ Q) where
  iso : p.f ⋙ F ≅ s.pullG (.clear _) ⋙ q.f

namespace Along
variable {p : W.Paint P} {q : V.Paint Q} {s : W.Step V} {F : P ⥤ Q} [F.Additive]
variable (h : p.Along q s F)

abbrev isoObs : p.obs ⋙ Obj.change F ≅ s.obsG (.clear _) ⋙ q.obs :=
  Obj.changeSq h.iso

section Slot
variable {x : W.Tray} {y : V.Tray}
variable (hx : x.Blank) (hy : y.Blank) (e : s.MatchTray x y)

def txn :
    Txn (Obj.change F) s.tm (p.tray x) (q.tray y) :=
  (s.slotTxnG hx hy e).rebase (p.txn x.w x.ps) (q.txn y.w y.ps) h.isoObs
    ((s.slotTxnG hx hy e).transfers_rebase (p.txn x.w x.ps) (q.txn y.w y.ps)
      h.isoObs s.rays (p.trayPM hx).toIsWeak (q.trayPM hy).toIsWeak hx.pm.conc_high)

lemma square :
    (s.slotTxnG hx hy e).Square (h.txn hx hy e)
      (p.txn x.w x.ps) (q.txn y.w y.ps) h.isoObs :=
  Txn.square_rebase ..

lemma repIso {d : W.T} {a b} (t : RepAt x.slot d a) (t' : RepAt y.slot (s.tm d) b) :
    (h.txn hx hy e).repIso (p.rep t) (q.rep t') =
      h.iso.app a ≪≫ q.f.mapIso ((s.slotTxnG hx hy e).repIso t t') :=
  Txn.repIso_rebase ..

variable {x' : W.Tray} {y' : V.Tray}
variable {d d' : W.T} {c c' : V.T}
variable {f : Sat x.slot x'.slot d} {g : Sat y.slot y'.slot c}
variable {hx hy e} {hx' : x'.Blank} {hy' : y'.Blank} {e' : s.MatchTray x' y'}

lemma rel (hf : (s.slotTxnG hx hy e).Rel (s.slotTxnG hx' hy' e') f g) :
    (h.txn hx hy e).Rel (h.txn hx' hy' e') (p.push f) (q.push g) :=
  (h.square ..).rel (h.square ..) hf (p.rel _) (q.rel _)

end Slot

section Model
variable {x : W.α → Wrd W.I} {y : V.α → Wrd V.I}

abbrev model (hx : W.Valid x) (e : s.word x = y) :
    Txn (Obj.change F) s.tm (p.pa x) (q.pa y) :=
  h.txn (.nil hx _) (.nil (e ▸ s.valid hx) _) ⟨e, by simp⟩

lemma model_square (hx : W.Valid x) (e : s.word x = y) :
    (s.txnToG _ hx e).Square (h.model hx e)
      (p.txn x []) (q.txn y []) h.isoObs := by
  have hy := e ▸ s.valid hx
  have hex : s.txnToG (.clear _) hx e =
      s.slotTxnG (.nil hx _) (.nil hy _) ⟨e,by simp⟩ := by
    have t : (s.txnToG (.clear _) hx e).NatRel
        (s.slotTxnG (.nil hx _) (.nil hy _) ⟨e,by simp⟩) (𝟙 _) (𝟙 _) :=
      s.slotTxnG_π (.nil hx _) (.nil hy _) _
    apply Txn.ext; intro a; apply Iso.ext
    have z := (t a).symm
    erw [Γmap_id,Γmap_id,NatTrans.id_app,NatTrans.id_app,
      CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id] at z
    exact z
  rw [hex]
  exact h.square ..

end Model

lemma natRel_π {x : W.Tray} {y : V.Tray}
    (hx : x.Blank) (hy : y.Blank) (e : s.MatchTray x y) :
    (h.model hx.valid e.w).NatRel (h.txn hx hy e)
      (QSlot.π _ x.ps) (QSlot.π _ y.ps) :=
  (h.model_square ..).natRel (h.square ..)
    (s.slotTxnG_π hx hy e) p.txn_π q.txn_π

end Along

open Limb

/-- Tensor comparison of coefficients for a split into limbs. -/
structure Pair (L M : W.Limb) (p : L.wx.Paint P) (q : M.wx.Paint Q) (r : W.Paint R)
    (K : BiAdd P Q R) where
  apart : L.Apart M
  cmp : apart.tensor.Compare K p.f q.f r.f

namespace Pair

variable {L M : W.Limb} {K : BiAdd P Q R}
variable {p : L.wx.Paint P} {q : M.wx.Paint Q} {r : W.Paint R}
variable (h : Pair L M p q r K)

abbrev cmpObs := h.cmp.day

section Slot
variable {x : L.wx.Tray} {y : M.wx.Tray} {z : W.Tray}
variable (w : QWeft L M (.clear _) x y z)

def stack : Stack K.day (L.joinMap M) (p.tray x) (q.tray y) (r.tray z) :=
  w.stack.rebase (p.txn x.w x.ps) (q.txn y.w y.ps) (r.txn z.w z.ps) h.cmpObs
    (w.stack.transfers_rebase (p.txn x.w x.ps) (q.txn y.w y.ps) (r.txn z.w z.ps) h.cmpObs
      (L.raysLeft M) (L.raysRight M) (p.trayPM w.left_blank).toIsWeak
      (q.trayPM w.right_blank).toIsWeak (r.trayPM w.final_blank).toIsWeak
      w.left_blank.pm.conc_high w.right_blank.pm.conc_high
      ((p.trayPM w.left_blank).repr_high.mono fun _ => day_left_exact K)
      (fun _ => ⟨inferInstance,inferInstance⟩))


lemma square :
    w.stack.Square (h.stack w) (p.txn x.w x.ps) (q.txn y.w y.ps) (r.txn z.w z.ps) h.cmpObs :=
  Stack.square_rebase ..

lemma repIso {a b c d e} (t : RepAt x.slot d a) (u : RepAt y.slot e b)
    (v : RepAt z.slot (L.joinMap M d e) c) :
    (h.stack w).repIso (p.rep t) (q.rep u) (r.rep v) =
      h.cmp.app a b ≪≫ r.f.mapIso (w.stack.repIso t u v) :=
  Stack.repIso_rebase ..

variable {w}

lemma rel {x' : L.wx.Tray} {y' : M.wx.Tray} {z' : W.Tray}
    {w' : QWeft L M (.clear _) x' y' z'} {a b c}
    {f : Sat x.slot x'.slot a}
    {g : Sat y.slot y'.slot b}
    {l : Sat z.slot z'.slot c}
    (hr : w.stack.Rel w'.stack f g l) :
    (h.stack w).Rel (h.stack w') (p.push f) (q.push g) (r.push l) :=
  (h.square _).rel (h.square _) hr (p.rel _) (q.rel _) (r.rel _)

end Slot

section Model
variable {x : W.α → Wrd L.I} {y : W.α → Wrd M.I} {z : W.α → Wrd W.I}
variable (w : Weft L M x y z)

abbrev model : Stack K.day (L.joinMap M) (p.pa x) (q.pa y) (r.pa z) :=
  h.stack (w.nil (.clear _))

lemma model_square :
    (w.stack (.clear _)).Square (h.model w)
      (p.txn x []) (q.txn y []) (r.txn z []) h.cmpObs := by
  rw [← Weft.nil_stack]
  exact h.square _

end Model

lemma natRel_π {x : L.wx.Tray} {y : M.wx.Tray} {z : W.Tray}
    (w : QWeft L M (.clear _) x y z) :
    (h.model w.toWeft).NatRel (h.stack w)
      (QSlot.π _ x.ps) (QSlot.π _ y.ps) (QSlot.π _ z.ps) :=
  (h.model_square _).natRel (h.square _) w.natRel_π p.txn_π q.txn_π r.txn_π

end Pair
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint
