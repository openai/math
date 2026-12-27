module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Inverted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Cuts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-! ## Changing coefficients on quotient presentations -/

namespace BSD.SharedCat
open P2

variable {I T C D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Category* D]

namespace QSlot
variable [Abelian C] [Abelian D]
variable {ps : List (Cut T)}

lemma isQuotient_iso {X Y : T ⥤ C} (f : X ⟶ Y) [IsIso f] : IsQuotient X [] f :=
  fun x =>
  { kills := by simp [Kills]
    epi := by infer_instance
    factors := fun g _ => ⟨inv (f.app x) ≫ g, IsIso.hom_inv_id_assoc ..⟩ }

lemma IsQuotient.whisker {X Y : T ⥤ C} {f : X ⟶ Y} (h : IsQuotient X ps f)
    (F : C ⥤ D) [PreservesFiniteColimits F] :
    IsQuotient (X ⋙ F) ps (Functor.whiskerRight f F) := by
  rw [← (π_isQuotient X ps).fac_iso_hom h, Functor.whiskerRight_comp]
  exact (isQuotient_whiskerRight_π F X ps).comp (isQuotient_iso _)

lemma IsQuotient.push {X Y : Sh I T C} {f : X ⟶ Y} (h : IsQuotient X ps f)
    (F : C ⥤ D) [PreservesFiniteColimits F] :
    IsQuotient ((Sh.push F).obj X) ps ((Sh.push F).map f) := by
  have : PreservesFiniteColimits ((Functor.whiskeringRight (Chart I) C D).obj F) := by
    constructor; intro J _ _; infer_instance
  exact h.whisker _

omit [Abelian D] in
lemma Reg.push {X : Sh I T C} {p} (h : Reg X p) (F : C ⥤ D)
    [PreservesFiniteLimits F] :
    Reg ((Sh.push F).obj X) p := by
  have : PreservesFiniteLimits ((Functor.whiskeringRight (Chart I) C D).obj F) := by
    constructor; intro J _ _; infer_instance
  exact h.map _

end QSlot

namespace Sat

lemma InvertedBy.push {X Y : Sh I T C} {d e} {f : Sat X Y d} {g : Sat Y X e}
    (h : f.InvertedBy g) (F : C ⥤ D) : (f.push F).InvertedBy (g.push F) :=
  h.map _

lemma Slides.push {X : Sh I T C} {d p} (h : Slides X d p) (F : C ⥤ D) :
    Slides ((Sh.push F).obj X) d p :=
  h.map _

lemma Slides.of_iso {X Y : T ⥤ C} {d p} (h : Slides X d p) (e : X ≅ Y) :
    Slides Y d p := by
  refine ⟨(h.sat.append e.hom).prepend e.inv, fun x y g => ?_⟩
  have a := h.refines x y g
  refine ⟨a.le, ?_⟩
  rw [prepend_app, append_app, Category.assoc, Category.assoc,
    ← e.hom.naturality, a.eq_assoc, id_app, id_app,
    ← e.inv.naturality_assoc, e.inv_hom_id_app, Category.comp_id]

lemma Slides.quot [Abelian C] {X Y : T ⥤ C} {d p ps} {f : X ⟶ Y}
    (h : Slides X d p) (hf : QSlot.IsQuotient X ps f) : Slides Y d p :=
  (h.qslot ps).of_iso ((QSlot.π_isQuotient _ _).iso hf)

open QSlot

lemma Slides.iso_inc {X : T ⥤ C} {a b : Cut T}
    (h : Slides X (b.val - a.val) a) (hb : ∀ d, IsIso (inc X b d))
    (d : T) : IsIso (inc X a d) := by
  have e : h.inverted.cost = b := Subtype.ext (add_sub_cancel _ _)
  refine h.inverted.iso_app (sub_add_cancel d a.val).le (sub_add_cancel ..).ge ?_ ?_
  · rw [e]; exact fun _ => by infer_instance
  · rw [e]; exact hb _

lemma InvertedBy.iso_at {X Y : T ⥤ C} {d e} {f : Sat X Y d} {g : Sat Y X e}
    (h : f.InvertedBy g) {a : Cut T} (ha : d + e = a.val)
    (hx : ∀ z, IsIso (inc X a z)) (hy : ∀ z, IsIso (inc Y a z))
    {z v} (he : z + d = v) : IsIso (f.app z v he.le) := by
  have k : h.cost = a := Subtype.ext ha
  apply h.iso_app _ he.ge
  · rw [k]; exact fun _ => by infer_instance
  · rw [k]; exact hy _

lemma iso_inc_push {X : Sh I T C} {a : Cut T} {z} (h : IsIso (inc X a z))
    (F : C ⥤ D) : IsIso (inc ((Sh.push F).obj X) a z) :=
  inferInstanceAs (IsIso (((Functor.whiskeringRight (Chart I) C D).obj F).map (inc X a z)))

end Sat
end BSD.SharedCat

namespace BSD.P4.WX

open P2 SharedCat QSlot _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound LegTwist

variable {C : Context} (W : WX C)

/-- Short names for precision realization. -/
abbrev XQ := W.XG (.rat _)

abbrev XPrec (N : W.α → ℝ) (w) := (W.shPrec N).obj (W.XQ w)

variable {W} (N : W.α → ℝ)

abbrev paidSat {X Y : W.RatSh} {d} (f : Sat X Y d) :
    Sat ((W.shPrec N).obj X) ((W.shPrec N).obj Y) d :=
  (f.push W.changeArch).push (W.changeMist N)

lemma reg_prec {X : W.RatSh} {p} (h : Reg X p) :
    Reg ((W.shPrec N).obj X) p :=
  (h.push W.changeArch).push (W.changeMist N)

lemma reg_legQ {w} (hw : W.Valid w) (x : W.I) (l : Cut W.L) :
    Reg (W.XQ w) (legCut x l) :=
  W.loose_rat.reg_leg hw x l

lemma reg_legPrec {w} (hw : W.Valid w) (x : W.I) (l : Cut W.L) :
    Reg (W.XPrec N w) (legCut x l) :=
  reg_prec N (reg_legQ hw x l)

lemma reg_pinPrec {w} (hw : W.Valid w) (x : W.I) (p : Cut W.P) :
    Reg (W.XPrec N w) (pinCut x p) :=
  reg_prec N (W.reg_pin _ hw x p)

lemma paid_inv {X Y : W.RatSh} {d e} {f : Sat X Y d} {g : Sat Y X e}
    (h : f.InvertedBy g) :
    (paidSat N f).InvertedBy (paidSat N g) :=
  (h.push W.changeArch).push (W.changeMist N)

abbrev Tray.πPrec (v : W.Tray) : W.XPrec N v.w ⟶ v.slotPrec N :=
  (W.shPrec N).map (v.πG _)

lemma Tray.isQuot_prec (v : W.Tray) : IsQuotient _ v.ps (v.πPrec N) :=
  ((π_isQuotient (W.XQ _) v.ps).push W.changeArch).push (W.changeMist N)

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
