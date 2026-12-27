module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian

/-!
# Unit cuts

Cuts acting by isomorphisms; closure under quotients, sums and extensions.
Also the two-step division criterion for gap separation.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.SharedCat.QSlot

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]

/-- Increase by the cut is an isomorphism. -/
def UnitCut (F : T ⥤ C) (p : Cut T) : Prop := IsIso (increase F p)

namespace UnitCut

variable {F G H : T ⥤ C} {p q : Cut T}

theorem iff_sat : UnitCut F p ↔ ((Sat.id F).relax p.2).IsInvertible :=
  (Sat.IsInvertible.iff_asNat' (f := (Sat.id F).relax p.2)).symm

theorem sat (h : UnitCut F p) : ((Sat.id F).relax p.2).IsInvertible :=
  iff_sat.mp h

theorem inc_iso (h : UnitCut F p) (x : T) : IsIso (inc F p x) :=
  h.sat.app_eq (sub_add_cancel x _)

theorem map_iso (h : UnitCut F p) {x y : T} (f : x ⟶ y) (e : x + p = y) :
    IsIso (F.map f) := by
  convert h.sat.app_eq e
  rw [Sat.relax_app, Sat.id_app]
  congr

theorem reg (h : UnitCut F p) : Reg F p :=
  fun x => letI := h.inc_iso x; inferInstance


theorem iff_inc : UnitCut F p ↔ ∀ x, IsIso (inc F p x) :=
  NatTrans.isIso_iff_isIso_app (increase F p)

theorem zero (F : T ⥤ C) : UnitCut F 0 :=
  iff_sat.mpr (Sat.IsInvertible.id F)

theorem add (hp : UnitCut F p) (hq : UnitCut F q) : UnitCut F (p+q) := by
  have h := hp.sat.comp hq.sat
  rw [Sat.relax_comp, Sat.id_comp, Sat.relax_relax] at h
  exact iff_sat.mpr h

theorem of_iso (hp : UnitCut F p) (e : F ≅ G) : UnitCut G p := by
  refine iff_inc.mpr fun x => ?_
  unfold inc
  rw [← isIso_comp_left_iff (e.hom.app _), ← e.hom.naturality,
    isIso_comp_right_iff]
  exact hp.inc_iso x

theorem map (hp : UnitCut F p) {D : Type*} [Category* D] (B : C ⥤ D) :
    UnitCut (F ⋙ B) p :=
  iff_inc.mpr fun x =>
    letI := hp.inc_iso x
    inferInstanceAs (IsIso (B.map (inc F p x)))

theorem back (hp : UnitCut F p) (t : T) :
    UnitCut (Sat.translateBack t ⋙ F) p :=
  iff_inc.mpr fun x => hp.map_iso ((Sat.translateBack t).map _) (by
    change x - (p : T) - t + p = x - t
    abel)


theorem of_slides (hp : UnitCut F p) (hs : Sat.Slides F ((p : T) - q) q) :
    UnitCut F q := by
  have hc : hs.inverted.cost = p := Subtype.ext (by
    change (q : T) + ((p : T) - q) = p
    abel)
  have h : UnitCut F hs.inverted.cost := hc.symm ▸ hp
  exact iff_sat.mpr (.of_app₀ fun x => hs.inverted.iso_app le_rfl le_rfl h.reg (h.inc_iso _))

variable [Abelian C]

theorem qslot (h : UnitCut F p) (ps : List (Cut T)) : UnitCut (QSlot F ps) p := by
  have k := h.sat.qslot ps
  rw [Sat.relax_qslot, Sat.id_qslot] at k
  exact iff_sat.mpr k


theorem extension {f : F ⟶ G} {g : G ⟶ H}
    (s : IsSES f g) (h : UnitCut F p) (k : UnitCut H p) :
    UnitCut G p := by
  refine iff_inc.mpr fun x => ?_
  have := h.inc_iso x
  have := k.inc_iso x
  exact (s.app _).isIso_middle (s.app _) (inc F p x) (inc G p x) (inc H p x)
    (f.naturality _) (g.naturality _)

/-- Invertibility on two pieces implies invertibility on their sum. -/
theorem slot_add (hq : Reg F q) {r : Cut T}
    (hr : UnitCut (QSlot F [r]) p)
    (h : UnitCut (QSlot F [q]) p) :
    UnitCut (QSlot F [r+q]) p :=
  extension (hq.ses_tail_shrink r) (hr.back _) h


theorem slot_zero (F : T ⥤ C) (p : Cut T) : UnitCut (QSlot F [0]) p := by
  have e := zero F
  refine iff_inc.mpr fun x => ?_
  have hz y := (e.reg.ses_app y).isIso_f_iff.mp (e.inc_iso y)
  exact (hz _).isIso (hz _) _

theorem res {ps qs : List (Cut T)} (h : UnitCut (QSlot F ps) p)
    (hr : Restr F ps qs) : UnitCut (QSlot F qs) p := by
  let f := (Sat.id F).relax p.2
  have h₁ : (f.qslot ps).IsInvertible := by
    dsimp [f]
    rw [Sat.relax_qslot, Sat.id_qslot]
    exact h.sat
  have := h₁.res hr hr
  dsimp [f] at this
  rw [Sat.relax_qslot, Sat.id_qslot] at this
  exact iff_sat.mpr this


/-- Two-step division criterion for gap separation.

Goal: `b` is a unit on the slot of `a,z`. The other four vanishing/unit
hypotheses come respectively from two thick contacts, an edge guard and
pin-leg crossover. -/
theorem two_step {a b z m : Cut T}
    (rb : Reg (QSlot F [z]) b)
    (rq : Reg (QSlot F [p]) q)
    (hp : Killed (QSlot F [a,z]) p)
    (hq : Killed (QSlot F [b,z]) q)
    (hg : Killed (QSlot F [q,p]) m)
    (hu : UnitCut (QSlot F [z]) m) :
    UnitCut (QSlot F [a,z]) b := by
  -- On the p-slot q divides m, so q is a unit on the z,p-slot
  have hzm : UnitCut (QSlot F [z,p]) m :=
    hu.res (killed_of_subset _ (by simp))
  have hzq : UnitCut (QSlot F [z,p]) q :=
    of_slides (F := QSlot (QSlot F [p]) [z]) hzm
      ((Sat.Slides.of_killed rq hg).qslot [z])
  -- Pass to a,z
  have haq : UnitCut (QSlot F [a,z]) q := hzq.res (by
    intro t ht
    simp at ht
    rcases ht with rfl|rfl
    · exact killed _ (by simp)
    · exact hp)
  -- On z, b divides q
  exact of_slides (F := QSlot (QSlot F [z]) [a]) haq
    ((Sat.Slides.of_killed rb hq).qslot [a])

end UnitCut


end BSD.SharedCat.QSlot

end OAI.NumberTheory.BirchSwinnertonDyer
