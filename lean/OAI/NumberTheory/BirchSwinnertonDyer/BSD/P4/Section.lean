module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Grow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Window slot and section cells

Slots on the integral coefficient model (including the expanded leg
twists), also after a strict coefficient change. We apply the coefficient
change to the ambient sheaf, then take the quotient slot; so the slot in
the new coefficients is definitionally a quotient. Passage through a
coefficient change uses `Txn.pushSlot`, the identification on sections.

Nominally also use the identity coefficient change (`Glass.clear`) on the
integral model. Use `W.XG_clear` to switch to the underlying `W.X`. This
identity is expensive as a definitional equality, so `XG` is not exposed.

-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat
open _root_.CategoryTheory CategoryTheory Limits Log

namespace WX
variable {C : Context} (W : WX C) (g : Glass C.R)

/-- Model with coefficients changed via g. -/
def XG (w : W.α → Wrd W.I) : Sh W.I W.T (Obj (W.vpG g)) :=
  -- Truly hide the entire family during kernel replay even with private imports.
  let f := fun {C} (W : WX C) (g : Glass C.R) w =>
    (Sh.push (Obj.change (g.pushVP W))).obj (W.X w)
  (Classical.choice (α := {z // z = @f}) ⟨⟨_, rfl⟩⟩).1 W g w

lemma XG_def (w) : W.XG g w = (Sh.push (Obj.change (g.pushVP W))).obj (W.X w) := by
  unfold XG
  dsimp only
  generalize Classical.choice _ = s
  rw [s.property]

lemma XG_clear (w) : W.XG (.clear _) w = W.X w :=
  (W.XG_def ..).trans (Sh.push_id_obj
    ((Obj.change_congr (Glaze.Chg.id_pushVP _)).trans Obj.change_id) _)

lemma XG_trans (k : g.Over) (w) :
    W.XG (g.trans k) w = (Sh.push (Obj.change (k.pushVP W))).obj (W.XG g w) := by
  rw [XG_def, XG_def]
  exact Sh.push_comp_obj
    ((Obj.change_congr (g.trans_pushVP W k)).trans (Obj.change_comp ..)) _

lemma isPMatG {w} (h : W.Valid w) :
    IsPMat W.rays (W.XG g w) := by
  rw [XG_def]; exact (W.isPMat h).change _

variable {W g}

namespace Tray
variable (x : W.Tray)

/-- Slot sheaf, after coefficient change. -/
abbrev slotG (g : Glass C.R) := QSlot (W.XG g x.w) x.ps

/-- Slot sheaf. -/
abbrev slot := x.slotG (.clear _)

abbrev πG (g : Glass C.R) : W.XG g x.w ⟶ x.slotG g := QSlot.π _ _

abbrev π : W.XG (.clear _) x.w ⟶ x.slot := x.πG _

lemma cut_slotG (p) (g) : (x.cut p).slotG g = QSlot (x.slotG g) [p] := rfl

/-- Regularity condition for a tray, after coefficient change. -/
structure BlankG (g : Glass C.R) : Prop where
  valid : W.Valid x.w
  regular : QSlot.Regular (W.XG g x.w) x.ps

/-- Regularity condition for a tray. -/
abbrev Blank := x.BlankG (.clear _)

variable {x}

namespace BlankG

lemma nil {w : W.α → Wrd W.I} (hw : W.Valid w) (g : Glass C.R) :
    (Tray.mk w [] : W.Tray).BlankG g := ⟨hw,QSlot.regular_nil _⟩

lemma subperm (h : x.BlankG g) {y : W.Tray} (hw : x.w = y.w)
    (hp : List.Subperm y.ps x.ps) :
    y.BlankG g :=
  ⟨hw ▸ h.valid,hw ▸ h.regular.subperm hp⟩

lemma same (h : x.BlankG g) {y} (e : x.Same y) : y.BlankG g :=
  h.subperm e.w e.ps.symm.subperm

lemma tail {p} (h : (x.cut p).BlankG g) : x.BlankG g :=
  ⟨h.valid,h.regular.tail⟩

lemma head {p} (h : (x.cut p).BlankG g) : QSlot.Reg (x.slotG g) p :=
  h.regular.head

lemma more (h : x.BlankG g) (k : g.Over) : x.BlankG (g.trans k) :=
  ⟨h.valid,by rw [XG_trans]; exact h.regular.push _⟩

lemma push (h : x.Blank) (g : Glass C.R) : x.BlankG g :=
  h.more g

lemma ambient (h : x.BlankG g) : IsPMat W.rays (W.XG g x.w) :=
  W.isPMatG g h.valid

lemma pm (h : x.BlankG g) : IsPMat W.rays (x.slotG g) :=
  h.ambient.qslot h.regular

end BlankG

private def permIso' (X Y : Sh W.I W.T (Obj (W.vpG g))) (e : X = Y)
    {ps qs : List (Cut W.T)} (h : ps.Perm qs) :
    QSlot X ps ≅ QSlot Y qs := by
  subst Y
  exact QSlot.perm _ h

private lemma iso_same {y} (e : x.Same y) :
    Nonempty (x.slotG g ≅ y.slotG g) :=
  ⟨permIso' _ _ (congrArg _ e.w) e.ps⟩

end Tray

namespace Box
variable (x : W.Box)

/-- Sections after coefficient change. -/
abbrev secG (g : Glass C.R) := (Γ (x.slotG g)).obj x.d

/-- Sections of the box. -/
abbrev sec := x.secG (.clear _)


/-- Soundness: regular slot and concentration at this twist. -/
structure SoundG (g : Glass C.R) : Prop where
  blank : x.BlankG g
  conc : Concentrated (x.slotG g) x.d

abbrev Sound := x.SoundG (.clear _)

variable {x}

lemma SoundG.same (h : x.SoundG g) {y} (e : x.Same y) : y.SoundG g := by
  refine ⟨h.blank.same e.toSame, ?_⟩
  rw [← e.d]
  exact h.conc.of_iso (Tray.iso_same e.toSame).some

lemma isZero_same {y} (e : x.Same y) (h : IsZero (x.secG g)) :
    IsZero (y.secG g) := by
  unfold secG
  rw [← e.d]
  exact h.of_iso (((Γiso (Tray.iso_same e.toSame).some).app x.d).symm)

end Box
end WX

variable {C : Context}

/-- Window coefficient functor on observations. -/
abbrev Glaze.Chg.change {g : Glaze} (k : g.Chg) (W : WX C) :=
  Obj.change (k.pushVP W)

lemma Glaze.Chg.id_change (g : Glaze) (W : WX C) :
    (id g).change W = 𝟭 _ :=
  (Obj.change_congr (id_pushVP _)).trans Obj.change_id

lemma Glaze.Chg.comp_change {g : Glaze} (k : g.Chg) (l : k.Over) (W : WX C) :
    k.change W ⋙ l.change W = (k.trans l).change W :=
  ((Obj.change_congr (k.trans_pushVP W l)).trans (Obj.change_comp ..)).symm

namespace WX
variable (W : WX C) (g : Glass C.R)

/-- Transaction from the underlying integral model. -/
abbrev pushModel (w) : Txn (g.change W) (TMap.id _) (W.X w) (W.XG g w) :=
  Txn.canon _ (W.XG_def ..).symm

/-- Transaction for a further change. -/
abbrev moreX (k : g.Over) (w) :
    Txn (k.change W) (TMap.id _) (W.XG g w) (W.XG (g.trans k) w) :=
  Txn.canon _ (W.XG_trans ..).symm

lemma moreX_id (w) :
    W.moreX g (.id _) w =
      (Txn.id _).changeF (eqToIso (Glaze.Chg.id_change _ W).symm) :=
  Txn.canon_id _

lemma pushModel_trans (k : g.Over) (w) :
    W.pushModel (g.trans k) w =
      ((W.pushModel g w).trans (W.moreX g k w)).changeF
        (eqToIso (g.comp_change k W)) :=
  Txn.canon_trans (g.comp_change k W) (W.XG_def ..).symm (W.XG_trans ..).symm

lemma moreX_trans (k : g.Over) (l : k.Over) (w) :
    W.moreX g (k.trans l) w =
      ((W.moreX g k w).trans (W.moreX (g.trans k) l w)).changeF
        (eqToIso (k.comp_change l W)) :=
  Txn.canon_trans (k.comp_change l W) (W.XG_trans ..).symm (W.XG_trans ..).symm

/-- Change of coefficients out of the clear model. -/
abbrev pushX (w) : Txn (g.change W) (TMap.id _) (W.XG (.clear _) w) (W.XG g w) :=
  W.moreX (.clear _) g w

variable {W g}

namespace Tray
variable (x : W.Tray) (g : Glass C.R)

/-- Slot comparison for a further coefficient change. -/
abbrev moreSlot (k : g.Over) :
    Txn (k.change W) (TMap.id _) (x.slotG g) (x.slotG (g.trans k)) :=
  Txn.canonSlot _ (W.XG_trans ..).symm x.ps

lemma moreSlot_π (k : g.Over) :
    (W.moreX g k x.w).NatRel (x.moreSlot g k) (x.πG g) (x.πG (g.trans k)) :=
  Txn.natRel_canon_π _ _ _

lemma moreSlot_id :
    x.moreSlot g (.id _) =
      (Txn.id _).changeF (eqToIso (Glaze.Chg.id_change _ W).symm) :=
  Txn.canonSlot_id _ _

lemma moreSlot_trans (k : g.Over) (l : k.Over) :
    x.moreSlot g (k.trans l) =
      ((x.moreSlot g k).trans (x.moreSlot (g.trans k) l)).changeF
        (eqToIso (k.comp_change l W)) :=
  Txn.canonSlot_trans _ (k.comp_change l W) (W.XG_trans ..).symm (W.XG_trans ..).symm

abbrev pushSlot :
    Txn (g.change W) (TMap.id _) x.slot (x.slotG g) :=
  x.moreSlot (.clear _) g

end Tray


namespace Box

variable (x : W.Box)

/-- Identification of the section cell after changing coefficients. -/
abbrev moreSec (g : Glass C.R) (k : g.Over) :
    (k.change W).obj (x.secG g) ≅ x.secG (g.trans k) :=
  (x.moreSlot g k).app x.d

abbrev pushSec (g : Glass C.R) :
    (g.change W).obj x.sec ≅ x.secG g :=
  x.moreSec (.clear _) g

variable {x}

lemma SoundG.more (h : x.SoundG g) (k : g.Over) :
    x.SoundG (g.trans k) :=
  ⟨h.blank.more _,(x.moreSlot g k).conc h.conc⟩

lemma SoundG.push (h : x.Sound) (g : Glass C.R) :
    x.SoundG g := h.more g

end Box
end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
