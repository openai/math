module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Spool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WeftCoherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.TensorChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SpoolTxn

/-!
# Weaving gauges

For an external product via a weft, take as joint gauge the tensor
via the stack isomorphism. Then after any change of coefficients
the stack comparison in gauges has matrix the canonical comparison.
This makes the matrix of any external pair of arrows literally the
Kronecker product of the matrices in the two gauges.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Spool
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log

variable {C : Context} {g : Glass C.R} {W : WX C} {L M : W.Limb} {d : L.wx.T} {e : M.wx.T}

lemma spanned {x : W.Tray} {t : W.T} {X : W.vpG g} (p : Spool g x t X) :
    Vec.Spanned ((Γ (x.slotG g)).obj t) :=
  (Obj.spanned_iff _).mpr ⟨X, ⟨p.rep.iso.symm⟩⟩

variable {x : L.wx.Tray} {y : M.wx.Tray} {z : W.Tray}
variable {X : L.wx.vpG g} {Y : M.wx.vpG g}
variable (p : Spool g x d X) (q : Spool g y e Y) (w : L.QWeft M g x y z)

/-- Gauge by external pairing. -/
def pair : Spool g z (L.joinMap M d e) ((w.apart.tensorG g).obj X Y) :=
  ⟨w.final_blank, p.rep.viaStack w.stack q.rep⟩

variable (h : L.Apart M) (k : g.Over)

def kcmp : (h.tensorG g).Compare (h.tensorG (g.trans k))
    (k.pushVP L.wx) (k.pushVP M.wx) (k.pushVP W) :=
  k.map.compareTensor (h.cross g) (h.cross (g.trans k)) _ _ _

lemma kcmp_pointed : (kcmp h k).Pointed :=
  k.map.compareTensor_vec (h.cross g) (h.cross (g.trans k)) _ _ _ _ _

lemma repIso_more :
    (w.more k).stack.repIso (p.more k).rep (q.more k).rep ((p.pair q w).more k).rep =
      (kcmp w.apart k).app X Y := by
  have t := Stack.transAt_pt (S := w.stack) (S' := (w.more k).stack)
    (p := x.moreSlot g k) (q := y.moreSlot g k) (w := z.moreSlot g k)
    (kcmp_pointed w.apart k).day p.spanned q.spanned (fun _ _ => (w.pt_more k _ _).ge)
  exact t.repIso (p.along_more k) (q.along_more k) ((p.pair q w).along_more k)

/-! The tensor comparison itself compares identical matrices. -/

abbrev old (X : L.wx.vpG g) (Y : M.wx.vpG g) :=
  (k.pushVP W).obj ((h.tensorG g).obj X Y)
abbrev new (X : L.wx.vpG g) (Y : M.wx.vpG g) :=
  (h.tensorG (g.trans k)).obj ((k.pushVP L.wx).obj X) ((k.pushVP M.wx).obj Y)

variable (X Y) in
lemma kcmp_old (i : W.α) :
    page i ((kcmp h k).app X Y).hom = page i (𝟙 (old h k X Y)) := by rfl

variable (X Y) in
lemma kcmp_new (i : W.α) :
    page i ((kcmp h k).app X Y).hom = page i (𝟙 (new h k X Y)) := by
  rw [kcmp_old]
  ext a b
  exact map_mul k.f ((X.raw i).proj a.1 b.1) ((Y.raw i).proj a.2 b.2)

variable {X' : L.wx.vpG g} {Y' : M.wx.vpG g}

lemma page_new (f : old h k X Y ⟶ old h k X' Y') (a : new h k X Y ⟶ new h k X' Y')
    (e : a ≫ ((kcmp h k).app X' Y').hom = ((kcmp h k).app X Y).hom ≫ f) (i : W.α) :
    page i f = page i a := by
  have t := congrArg (page i) e.symm
  erw [page_comp, page_comp, kcmp_old X Y, kcmp_new X' Y', ← page_comp, ← page_comp,
    Category.id_comp, Category.comp_id] at t
  exact t

variable {x' : L.wx.Tray} {y' : M.wx.Tray} {z' : W.Tray}
variable (p' : Spool g x' d X') (q' : Spool g y' e Y') (w' : L.QWeft M g x' y' z')

lemma pair_page {f f' a}
    (r : (w.more k).stack.NatRel (w'.more k).stack f f' a) (i : W.α) :
    page i (((p.pair q w).more k).ink ((p'.pair q' w').more k) a) =
      mkron (page i ((p.more k).ink (p'.more k) f)) (page i ((q.more k).ink (q'.more k) f')) := by
  have e₀ := (w.more k).stack.repIso_sq (p.more k).rep (q.more k).rep
    ((p.pair q w).more k).rep (w'.more k).stack (p'.more k).rep (q'.more k).rep
      ((p'.pair q' w').more k).rep (r d e)
  rw [repIso_more, repIso_more] at e₀
  exact page_new w.apart k _ _ e₀ i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Spool
