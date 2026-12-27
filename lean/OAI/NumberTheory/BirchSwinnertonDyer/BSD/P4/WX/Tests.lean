module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Needle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Critical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Clear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Segment.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Glaze

/-!
# Testing the removal needle

We need:
* slot regularity for adding F and adding Z,
* critical leaf at two specific twists (omissions),
* a bill away from the leaf, paying for the denominator P modulo Z.

These are enough to open the gate and cross the lock; another bill
passes through the final check. In particular when also adding the
bill is regular, this gives an unambiguous solution.

The tests persist when changing twists or adding cuts away from the
leaf (when regularity still holds); we will use this to commute two
removals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Limits

namespace WX

variable {C : Context} {W : WX C}

namespace Box

variable {x y z : W.Box}

/-- Monicity upon a regular increase. -/
lemma rise_mono {p} (h : (x.toTray.cut p).Blank) :
    Mono (Fills.rise x p).hom := by
  let y := x.shift p.val
  have e : y.shift (-p.val) = x := Box.ext rfl rfl (add_neg_cancel_right ..)
  have s : x.Segment y (y.cut p) :=
    .insert y p (by rw [e]; exact .refl _) (.refl _) (.refl _)
  exact (s.exact h.tail h.tail h).2

variable {i : W.I} {V : Set W.I}

/-- Restricting by a regular cut whose omission has a critical leaf. -/
lemma iso_of_critical {p} (h : (x.toTray.cut p).Blank)
    (c : (x.shift (-p.val)).CriticalAt ∅ i) :
    IsIso (Fills.addCut x p).hom := by
  have s := Segment.insert x p (.refl _) (.refl _) (.refl _)
  have d := Critical.one c
  exact (s.ses (d.soundG h.tail) h.tail h).isIso_g_iff.mpr (d.isZero h.tail)


lemma CriticalAt.cut (h : x.CriticalAt V i) {p : Cut W.T}
    (off : i ∉ p.val.live 0) :
    (x.cut p).CriticalAt V i :=
  ⟨LegTwist.Away.cons.mpr ⟨off,h.away⟩,h.width,h.leg,h.margin,h.seam⟩

lemma CriticalAt.shift (h : x.CriticalAt V i) {d : W.T} (off : i ∉ d.live 0) :
    (x.shift d).CriticalAt V i := by
  have w : d.twist.width i = 0 := by
    rw [Twist.width_of_notMem_live (show i ∉ d.twist.live 0 from fun hi =>
      off (Or.inl hi)), map_zero]
  obtain ⟨_,s,l⟩ := (LegTwist.notMem_live ..).mp off
  refine ⟨h.away,?_,?_,h.margin, fun j hj => ?_⟩
  · simp [h.width,w]
  · simp [h.leg,l]
  · simpa [s] using h.seam j hj


@[reassoc]
lemma Fills.hom_comp (h : x.Fills y) (k : y.Fills z) :
    h.hom ≫ k.hom = (h.trans k).hom :=
  h.sends.hom_comp k.sends

lemma Fills.hom_map {a : W.Tray} {d e : W.T} (h : (a.box d).Fills (a.box e)) :
    h.hom = (Γ a.slot).map (homOfLE h.le) :=
  h.sends.hom_eq_map

variable {p bill : Cut W.T}

/-- A paid increase can factor through an increase by P. -/
lemma via_slide (s : Sat.Slides x.slot (bill.val-p.val) p) :
    ∃ f, (Fills.rise x p).hom ≫ f = (Fills.rise x bill).hom := by
  have k : Sat.Slides (Γ x.slot) (bill.val-p.val) p :=
    s.map (sections W.I _)
  rw [Fills.hom_map, Fills.hom_map]
  exact ⟨_,(k.factor (le_refl (x.d + bill.val))).symm⟩

/-- Factoring with P on the other side. -/
lemma via_slide_post {a : W.Tray} (s : Sat.Slides a.slot (bill.val-p.val) p)
    {d e} (pay : d + bill.val ≤ e)
    (h : ((a.box d).shift p.val).Fills ((a.box e).shift p.val)) :
    ∃ f, f ≫ (Fills.rise (a.box e) p).hom = h.hom := by
  have k : Sat.Slides (Γ a.slot) (bill.val-p.val) p :=
    s.map (sections W.I _)
  rw [Fills.hom_map,Fills.hom_map]
  exact ⟨_,(k.refines (d+p.val) e (by simpa [add_assoc] using pay)).eq⟩

end Box

namespace Needle

/-- Payment, slot slide and two omissions, without regularity tests. -/
structure Ready (n : W.Needle) (x y : W.Box) (bill : Cut W.T) (i : W.I) : Prop
    extends n.Pass x y where
  paid : x.d + bill.val ≤ y.d
  slides : Sat.Slides (y.toTray.cut n.Z).slot (bill.val-n.P.val) n.P
  gate : ((n.mid x y).shift (-n.F.val)).CriticalAt ∅ i
  check : (y.shift (-n.Z.val)).CriticalAt ∅ i
  away : i ∉ bill.val.live 0

namespace Ready

variable {n : W.Needle} {x y : W.Box} {bill : Cut W.T} {i : W.I}
variable (h : n.Ready x y bill i)
variable (F : (y.toTray.cut n.F).Blank) (Z : (y.toTray.cut n.Z).Blank)
include h

open Box.Fills

include F in
lemma iso : IsIso h.zig.gate :=
  Box.iso_of_critical F h.gate

lemma check_eq :
    h.zig.check = (addCut y n.Z).hom ≫ (rise (y.cut n.Z) n.P).hom :=
  (hom_comp ..).symm


section
include Z

lemma via_check : ∃ f, h.zig.check ≫ f = (rise y bill).hom := by
  have inst : IsIso (addCut (y.shift bill.val) n.Z).hom :=
    Box.iso_of_critical Z (by rw [Box.shift_comm]; exact h.check.shift h.away)
  obtain ⟨f,hf⟩ := Box.via_slide (x := y.cut n.Z) h.slides
  refine ⟨f ≫ inv (addCut (y.shift bill.val) n.Z).hom, ?_⟩
  rw [h.check_eq, Category.assoc, ← Category.assoc _ f, hf,
    ← cancel_mono (addCut (y.shift bill.val) n.Z).hom, Category.assoc,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id, hom_comp, hom_comp]

lemma mono (B : (y.toTray.cut bill).Blank) : Mono h.zig.check := by
  obtain ⟨f,hf⟩ := h.via_check Z
  have : Mono (h.zig.check ≫ f) := hf.symm ▸ Box.rise_mono B
  exact mono_of_mono _ f

lemma via_lock : ∃ f, f ≫ h.zig.check = h.zig.lock := by
  have inst := Box.iso_of_critical Z h.check
  obtain ⟨f,hf⟩ := Box.via_slide_post h.slides h.paid (.inc (add_le_add_left h.le _))
  refine ⟨(addCut (n.mid x y) n.Z).hom ≫ f ≫ inv (addCut y n.Z).hom, ?_⟩
  rw [h.check_eq, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, hf,
    hom_comp]
  rfl


include F

lemma solution : ∃ f, h.zig.Through f :=
  h.zig.exists_through (h.iso F) (h.via_lock Z)

lemma fired (B : (y.toTray.cut bill).Blank) : n.Fired x y :=
  ⟨h.toPass,h.iso F,h.mono Z B,h.solution F Z⟩

end


/-! ### Persistence -/

lemma shift {d e : W.T} (hd : i ∉ d.live 0) (he : i ∉ e.live 0)
    (pay : x.d + d + bill.val ≤ y.d + e) :
    n.Ready (x.shift d) (y.shift e) bill i where
  project := h.project
  cover := h.cover
  le := (le_add_of_nonneg_right bill.property).trans pay
  paid := pay
  slides := h.slides
  gate := by
    rw [show n.mid (x.shift d) (y.shift e) = (n.mid x y).shift d from
      Box.ext rfl rfl (add_right_comm ..), Box.shift_comm]
    exact h.gate.shift hd
  check := by rw [Box.shift_comm]; exact h.check.shift he
  away := h.away

lemma reset (d e : W.T) (hd : i ∉ (d - x.d).live 0) (he : i ∉ (e - y.d).live 0)
    (pay : d + bill.val ≤ e) :
    n.Ready (x.box d) (y.box e) bill i := by
  rw [show x.box d = x.shift (d - x.d) from Box.ext rfl rfl (add_sub_cancel ..).symm,
    show y.box e = y.shift (e - y.d) from Box.ext rfl rfl (add_sub_cancel ..).symm]
  exact h.shift hd he (by simpa)


lemma cut {p : Cut W.T} (hp : i ∉ p.val.live 0) :
    n.Ready (x.cut p) (y.cut p) bill i where
  project := h.project.cut p
  cover := (h.cover.cut p).trans (.of_subset rfl (List.Perm.swap ..).subset)
  le := h.le
  paid := h.paid
  slides := h.slides.descend ((Tray.Feeds.addCut y.toTray p).cut n.Z).restr
  gate := h.gate.cut hp
  check := h.check.cut hp
  away := h.away

end Ready

end Needle
end WX

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
