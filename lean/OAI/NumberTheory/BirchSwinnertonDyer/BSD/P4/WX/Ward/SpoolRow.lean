module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Spool.SpoolPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Lectern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Invoice.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FiRear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardWeft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Invoice.BillRow

/-!
# Horizontal inscriptions

Read jet rows in spools. The resulting entrywise matrices are
compatible with window steps and with external products; they satisfy
the movement identity.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log Spool

open scoped ObjLinear

variable {C : Context} {W U : WX C}
local notation "toF" => Glass.ratTowerPlus _

section
variable {ps : List (Cut W.T)} {x : W.I} {c : ℝ} (h : W.Ward ps x c) (r : W.Rear) (V : Primary)
variable {d : W.T} {X Y : W.vpG (.rat _)}
variable (a : Spool (.rat _) (W.shelf ps r.word) d X)
variable (b : Spool (.rat _) (W.shelf ps (r.voice V x c)) d Y)

def lettering (i : W.α) (p : Nat.Primes) (u : Module.Dual ℚ_[p] (V.dR p)) :=
  page i ((b.more (toF p)).ink (a.more (toF p)) ((h.jetRear r V p).row u))

lemma lettering_eq (i : W.α) (p : Nat.Primes) (u) :
    h.lettering r V a b i p u = ((h.read r V d a.rep b.rep i p).row u).matrix := by rfl

variable (s : W.Step U) {ps'} (k : U.Ward ps' (s.e x) c)
variable {d' : U.T}
variable {a' : Spool (.rat _) (U.shelf ps' (s.rear r).word) d' ((s.pullG (.rat _)).obj X)}
variable {b' : Spool (.rat _) (U.shelf ps' ((s.rear r).voice V (s.e x) c)) d' ((s.pullG (.rat _)).obj Y)}

lemma step_lettering (α : Match s a a') (β : Match s b b') (i : U.α) (p : Nat.Primes) (u) :
    k.lettering (s.rear r) V a' b' i p u = h.lettering r V a b (s.r i) p u :=
  congrArg (page i) ((β.more (toF p)).ink (α.more (toF p))
    (h.step_rowRear s k α.geometry.ps r V p u))

end

/-! Movement identity on joint gauges. -/

section
variable {ps : List (Cut W.T)} {x y : W.I} {c c' : ℝ} {V : Primary}
variable (h : W.Ward ps x c) (k : W.Ward ps y c') (r : W.Rear)
variable {d : W.T} {X Y Z : W.vpG (.rat _)}
variable (a : Spool (.rat _) (W.shelf ps r.word) d X)
variable (b : Spool (.rat _) (W.shelf ps (r.voice V x c)) d Y)
variable (b' : Spool (.rat _) (W.shelf ps (r.voice V y c')) d Z)
variable (j : W.Invoice ps V x y c c')

lemma move_lettering (i : W.α) (p : Nat.Primes) (u) :
    k.lettering r V a b' i p u * ((page i (b.ink b' (j.move r))).map (C.R.af p)) =
      h.lettering r V a b i p u := by
  have t : page i ((b.more (toF p)).ink (b'.more (toF p)) (j.movePlus r p)) =
      (page i (b.ink b' (j.move r))).map (C.R.af p) :=
    congrArg (page i) (b.ink_cast b' (toF p) (j.move r))
  erw [lettering, lettering, ← t, ← page_comp,
    ← ink_comp (b.more (toF p)) (b'.more (toF p)) (a.more (toF p)), j.move_row r h k]

lemma iso_invoice (hb : W.b.Bounded) :
    IsIso (b.ink b' (j.move r)) := by
  have := j.isIso_move r hb
  exact b.iso_ink b' (j.move r)

end

/-! External products. -/

variable {L M : W.Limb} {ps : List (Cut W.T)} {c : ℝ}

/-- Projector after change to finite fiber. -/
def paper (X : W.vpG (.rat _)) (i : W.α) (p : Nat.Primes) :=
  page i (𝟙 (((toF p).pushVP W).obj X))

section
variable {x : L.I} {qs : List (Cut L.wx.T)}
variable (h : L.wx.Ward qs x c) (k : W.Ward ps (L.e x) c) (r : L.wx.Rear) (s : W.Rear)
variable (V : Primary)
variable {d : L.wx.T} {e : M.wx.T} {X Y : L.wx.vpG (.rat _)} {Z : M.wx.vpG (.rat _)} {z : M.wx.Tray}
variable (a : Spool (.rat _) (L.wx.shelf qs r.word) d X)
variable (b : Spool (.rat _) (L.wx.shelf qs (r.voice V x c)) d Y)
variable (t : Spool (.rat _) z e Z) (o : M.wx.Orderly z.ps)
variable (w : L.QWeft M (.rat _) (L.wx.shelf qs r.word) z (W.shelf ps s.word))
variable (v : L.QWeft M (.rat _) (L.wx.shelf qs (r.voice V x c)) z
  (W.shelf ps (s.voice V (L.e x) c)))

include o in
lemma lettering_left
    (g : ∀ i l m n, v.pair i (r.pair V x c i (l,m),n) =
      s.pair V (L.e x) c i (l,w.pair i (m,n)))
    (i : W.α) (p : Nat.Primes) (u) :
    k.lettering s V (pair a t w) (pair b t v) i p u =
      mkron (h.lettering r V a b i p u) (paper (W := M.wx) Z i p) := by
  have j := pair_page b t v (toF p) a t w
    (h.stack_row_left (V := V) k r s o p (w.more (toF p)) (v.more (toF p)) g u) i
  erw [ink_id (t.more (toF p))] at j
  exact j

end

section
variable {x : M.I} {qs : List (Cut M.wx.T)}
variable (h : M.wx.Ward qs x c) (k : W.Ward ps (M.e x) c) (r : M.wx.Rear) (s : W.Rear)
variable (V : Primary)
variable {d : M.wx.T} {e : L.wx.T} {X Y : M.wx.vpG (.rat _)} {Z : L.wx.vpG (.rat _)} {z : L.wx.Tray}
variable (a : Spool (.rat _) (M.wx.shelf qs r.word) d X)
variable (b : Spool (.rat _) (M.wx.shelf qs (r.voice V x c)) d Y)
variable (t : Spool (.rat _) z e Z) (o : L.wx.Orderly z.ps)
variable (w : L.QWeft M (.rat _) z (M.wx.shelf qs r.word) (W.shelf ps s.word))
variable (v : L.QWeft M (.rat _) z (M.wx.shelf qs (r.voice V x c))
  (W.shelf ps (s.voice V (M.e x) c)))

include o in
lemma lettering_right
    (g : ∀ i l m n, v.pair i (n,r.pair V x c i (l,m)) =
      s.pair V (M.e x) c i (l,w.pair i (n,m)))
    (i : W.α) (p : Nat.Primes) (u) :
    k.lettering s V (pair t a w) (pair t b v) i p u =
      mkron (paper (W := L.wx) Z i p) (h.lettering r V a b i p u) := by
  have j := pair_page t b v (toF p) t a w
    (h.stack_row_right (V := V) k r s o p (w.more (toF p)) (v.more (toF p)) g u) i
  erw [ink_id (t.more (toF p))] at j
  exact j

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward
