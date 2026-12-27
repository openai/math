module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-! # Shrinking exact sequences and division

We have

* `exact_π`, `Reg.ses` and their component versions: the defining sequence of a single cut;
* `shrink` and `tail`: moving the endpoints of a window;
* `exact_tail_shrink`, `Reg.ses_tail_shrink` and component versions;
* cancellation for relaxation along regular cuts, and division when the restriction
  to the cut is zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.SharedCat

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F G H K : T ⥤ C} {d e : T}
variable {x y z : T} {ps qs : List (Cut T)} {p q : Cut T}

namespace QSlot

open scoped Cut

/-- Natural transformation for increase, indexed by the final twist. -/
def increase (F : T ⥤ C) (p : Cut T) : Sat.translateBack (p : T) ⋙ F ⟶ F where
  app x := inc F p x
  naturality _ _ f := (F.map_comp ..).symm.trans
    (F.map_comp (homOfLE (sub_le_self _ p.2)) f)

@[simp]
lemma increase_app (F : T ⥤ C) (p : Cut T) (x : T) :
    (increase F p).app x = inc F p x := rfl

section

variable [HasZeroMorphisms C] [HasCokernels C]

/-- Shrink a window. -/
abbrev shrink (F : T ⥤ C) {p q : Cut T} (h : q ≤ p) : QSlot F [p] ⟶ QSlot F [q] :=
  res F [p] [q] (by
    rintro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact (killed _ List.mem_cons_self).mono h)

/-- Include at the tail of a window (increase the upper endpoint).
Allows also shrinking on the other end. -/
def tailTo (F : T ⥤ C) (p q r : Cut T) (h : r ≤ p + q) :
    Sat (QSlot F [p]) (QSlot F [r]) (q : T) :=
  descSat [p] (((Sat.id F).relax q.2).append (π F [r])) fun x y hxy => by
    intro a ha
    obtain rfl' : a = p := List.mem_singleton.mp ha
    subst a
    rw [Sat.append_app, Sat.relax_app, Sat.id_app, ← F.map_comp_assoc]
    apply (π_kills _ _ _).comp_zero _ List.mem_cons_self
    calc
      x - p + (r : T) ≤ x - p + ((p : T) + q) := add_le_add_right (show (r : T) ≤ (p : T) + q from h) _
      _ = x + q := by rw [← add_assoc, sub_add_cancel]
      _ ≤ y := hxy

@[reassoc (attr := simp)]
lemma π_tailTo (F : T ⥤ C) (p q r : Cut T) (h) (x y : T) (hxy) :
    (π F [p]).app x ≫ (tailTo F p q r h).app x y hxy =
      F.map (homOfLE ((le_add_of_nonneg_right q.2).trans hxy)) ≫ (π F [r]).app y := by
  simp [tailTo]

/-- Include at the tail of a window in the usual case. -/
abbrev tail (F : T ⥤ C) (p q : Cut T) :
    Sat (QSlot F [p]) (QSlot F [p + q]) (q : T) :=
  tailTo F p q _ le_rfl

variable {r : Cut T}

@[reassoc]
lemma tailTo_shrink_zero (F : T ⥤ C) (hq : q ≤ r) (hr : r ≤ p + q)
    (x y : T) (hxy) :
    (tailTo F p q r hr).app x y hxy ≫ (shrink F hq).app y = 0 := by
  rw [← cancel_epi ((π F [p]).app x), π_tailTo_assoc, π_res_app, comp_zero]
  exact (π_kills _ _ _).comp_zero _ List.mem_cons_self hxy

@[reassoc]
lemma shrink_tailTo (F : T ⥤ C) (hp : p ≤ r) (hr : r ≤ p + q)
    (x y : T) (hxy) :
    (shrink F hp).app x ≫ (tailTo F p q r hr).app x y hxy =
      (QSlot F [r]).map (homOfLE ((le_add_of_nonneg_right q.2).trans hxy)) := by
  rw [← cancel_epi ((π F [r]).app x), π_res_app_assoc, π_tailTo, NatTrans.naturality]

/-- Naturality of the tail inclusion for Sat maps; the intermediates
may be chosen independently. -/
@[reassoc]
lemma tailTo_sat (f : Sat F G d) (hr : r ≤ p + q) (x y z w : T)
    (hxy hyw hxz hzw) :
    (tailTo F p q r hr).app x y hxy ≫ (f.qslot [r]).app y w hyw =
      (f.qslot [p]).app x z hxz ≫ (tailTo G p q r hr).app z w hzw := by
  rw [← cancel_epi ((π F [p]).app x), π_tailTo_assoc, Sat.π_qslot, Sat.π_qslot_assoc,
    π_tailTo, f.pre_assoc, f.post_assoc]

end

variable [Abelian C] {r : Cut T}

lemma exact_π_app (F : T ⥤ C) (p : Cut T) (x : T) :
    ExactPair (inc F p x) ((π F [p]).app x) := by
  change ExactPair _ (𝟙 _ ≫ cokernel.π _)
  rw [Category.id_comp]
  exact ExactPair.cokernel _

lemma Reg.ses_app (hp : Reg F p) (x : T) :
    IsSES (inc F p x) ((π F [p]).app x) :=
  ⟨exact_π_app .., hp _, inferInstance⟩

lemma exact_π (F : T ⥤ C) (p : Cut T) :
    ExactPair (increase F p) (π F [p]) :=
  .of_app (exact_π_app _ _)

lemma Reg.ses (hp : Reg F p) : IsSES (increase F p) (π F [p]) :=
  .of_app hp.ses_app

lemma exact_π_app' (F : T ⥤ C) (p : Cut T) (h : x + p ≤ y) (g : y ≤ x + p) :
    ExactPair (F.map (homOfLE ((le_add_of_nonneg_right p.2).trans h)))
      ((π F [p]).app y) := by
  let k := homOfLE (le_sub_iff_add_le.mpr h)
  have : IsIso k :=
    ⟨homOfLE (sub_le_iff_le_add.mpr g), by subsingleton, by subsingleton⟩
  have ht : F.map (homOfLE ((le_add_of_nonneg_right p.2).trans h)) =
      F.map k ≫ inc F p y := F.map_comp ..
  rw [ht, exactPair_epi_comp_iff]
  exact exact_π_app ..

lemma Reg.ses_app' (hp : Reg F p) (h : x + p ≤ y) (g : y ≤ x + p) :
    IsSES (F.map (homOfLE ((le_add_of_nonneg_right p.2).trans h))) ((π F [p]).app y) :=
  ⟨exact_π_app' _ _ h g, hp.mono_map _ g, inferInstance⟩

lemma exact_tailTo_shrink_app (F : T ⥤ C) (hq : q ≤ r) (hr : r ≤ p + q)
    (h : x + q ≤ y) (g : y ≤ x + q) :
    ExactPair ((tailTo F p q r hr).app x y h) ((shrink F hq).app y) := by
  refine ExactPair.of_isCokernel (tailTo_shrink_zero ..)
    (CokernelCofork.IsColimit.ofπ' _ _ fun k hk => ?_)
  exact ⟨(exact_π_app' F q h g).desc ((π F [r]).app y ≫ k)
    (by rw [← π_tailTo_assoc F p q r hr x y h, hk, comp_zero]), by
      rw [← cancel_epi ((π F [r]).app y), π_res_app_assoc, ExactPair.g_desc]⟩

lemma Reg.mono_tailTo (hq : Reg F q) (hr : r ≤ p + q) (hr' : p + q ≤ r)
    (h : x + q ≤ y) (g : y ≤ x + q) :
    Mono ((tailTo F p q r hr).app x y h) := by
  have hx : x - p + r ≤ y := by
    calc
      _ ≤ x - p + ((p : T) + q) := add_le_add_right (show (r : T) ≤ _ from hr) _
      _ = x + q := by rw [← add_assoc, sub_add_cancel]
      _ ≤ y := h
  have hy : y ≤ x - p + r := by
    calc
      _ ≤ x + q := g
      _ = x - p + ((p : T) + q) := by rw [← add_assoc, sub_add_cancel]
      _ ≤ _ := add_le_add_right (show (p : T) + q ≤ _ from hr') _
  have e : ExactPair ((π F [p]).app x) (0 : _ ⟶ F.obj x) :=
    ⟨comp_zero, (ShortComplex.exact_iff_epi _ rfl).mpr (by infer_instance)⟩
  let b := homOfLE ((le_add_of_nonneg_right q.2).trans h)
  exact e.four_mono' (k' := 0) (exact_π_app' F r hx hy) (exact_π_app F p x).zero
    (𝟙 _) (F.map b) _ (𝟙 _) (by rw [Category.id_comp, ← F.map_comp]; rfl)
    (π_tailTo ..).symm (by simp) (by infer_instance) (hq.mono_map b g) (by infer_instance)

lemma exact_tail_shrink (F : T ⥤ C) (p q : Cut T) :
    ExactPair (tail F p q).asNat' (shrink F (show q ≤ _ from le_add_self)) :=
  .of_app fun _ =>
    exact_tailTo_shrink_app _ le_add_self le_rfl (sub_add_cancel ..).le (sub_add_cancel ..).ge

lemma Reg.ses_tail_shrink_app (hq : Reg F q) (p : Cut T)
    (h : x + q ≤ y) (g : y ≤ x + q) :
    IsSES ((tail F p q).app x y h) ((shrink F (show q ≤ _ from le_add_self)).app y) :=
  ⟨exact_tailTo_shrink_app _ _ _ h g, hq.mono_tailTo le_rfl le_rfl h g, inferInstance⟩

lemma Reg.ses_tail_shrink (hq : Reg F q) (p : Cut T) :
    IsSES (tail F p q).asNat' (shrink F (show q ≤ _ from le_add_self)) :=
  .of_app fun _ => hq.ses_tail_shrink_app p (sub_add_cancel ..).le (sub_add_cancel ..).ge

end QSlot

namespace Sat

open QSlot

lemma relax_injective (hp : Reg G p) (hle : d ≤ e) (hge : e ≤ d + p) :
    Function.Injective (fun f : Sat F G d => f.relax hle) := by
  intro f g h
  apply ext'
  intro x
  let j := homOfLE (add_le_add_right hle x)
  have := hp.mono_map j (by rw [add_assoc]; exact add_le_add_right hge x)
  rw [← cancel_mono (G.map j), post, post]
  exact congrArg (fun k : Sat F G e => k.app x (x + e) le_rfl) h

section

variable [HasZeroMorphisms C] [HasCokernels C]

lemma qslot_eq_zero_iff (f : Sat F G d) (ps : List (Cut T)) :
    f.qslot ps = 0 ↔ ∀ x y h, f.app x y h ≫ (π G ps).app y = 0 := by
  constructor
  · intro h x y e
    rw [← π_qslot, h, zero_app, Limits.comp_zero]
  · intro h
    ext x y e
    rw [← cancel_epi ((π F ps).app x), π_qslot, h, zero_app, Limits.comp_zero]

lemma qslot_relax_eq_zero (f : Sat F G d) (hle : d ≤ e) (h : d + p ≤ e) :
    (f.relax hle).qslot [p] = 0 := by
  rw [relax_qslot]
  ext x y hxy
  have hy : x + d + p ≤ y := by rw [add_assoc]; exact (add_le_add_right h x).trans hxy
  rw [relax_app, ← post _ le_rfl (homOfLE ((le_add_of_nonneg_right p.2).trans hy)),
    (killed _ List.mem_cons_self).eq_zero _ hy, Limits.comp_zero, zero_app]

end

section

variable [Abelian C]
variable (f : Sat F G d) (hp : Reg G p) (hf : f.qslot [p] = 0)

def divided (hp : Reg G p) (hf : f.qslot [p] = 0)
    (x y : T) (h : x + (d - p) ≤ y) : F.obj x ⟶ G.obj y :=
  (hp.ses_app' le_rfl le_rfl).lift (f.app x (y + p) (by
    rw [← sub_le_iff_le_add, add_sub_assoc]
    exact h)) ((qslot_eq_zero_iff ..).mp hf ..)

@[reassoc]
lemma divided_map (x y : T) (h : x + (d - p) ≤ y) :
    divided f hp hf x y h ≫ G.map (homOfLE (le_add_of_nonneg_right p.2)) =
      f.app x (y + p) (by rw [← sub_le_iff_le_add, add_sub_assoc]; exact h) :=
  IsSES.lift_f ..

/-- Division by a regular cut. -/
def divide (hp : Reg G p) (hf : f.qslot [p] = 0) : Sat F G (d - p) where
  app := divided f hp hf
  pre {x y z} g h := by
    have := (hp.ses_app' (x := z) le_rfl le_rfl).mono
    rw [← cancel_mono (G.map (homOfLE (le_add_of_nonneg_right p.2))), Category.assoc,
      divided_map, divided_map, f.pre]
  post {x y z} h g := by
    have := (hp.ses_app' (x := z) le_rfl le_rfl).mono
    rw [← cancel_mono (G.map (homOfLE (le_add_of_nonneg_right p.2))),
      Category.assoc, ← G.map_comp, divided_map]
    rw [show (g ≫ homOfLE (le_add_of_nonneg_right p.2)) =
      homOfLE (le_add_of_nonneg_right p.2) ≫ homOfLE (add_le_add_left g.le (p : T)) from
        Subsingleton.elim _ _, G.map_comp, divided_map_assoc, f.post]

@[simp]
lemma divide_relax :
    (f.divide hp hf).relax (sub_le_self _ p.2) = f := by
  ext x y h
  have := (hp.ses_app' (x := y) le_rfl le_rfl).mono
  rw [← cancel_mono (G.map (homOfLE (le_add_of_nonneg_right p.2))), f.post]
  exact divided_map f hp hf _ _ ((add_le_add_right (sub_le_self _ p.2) _).trans h)

lemma divide_unique (g : Sat F G (d - p))
    (hg : g.relax (sub_le_self _ p.2) = f) :
    f.divide hp hf = g :=
  relax_injective hp (sub_le_self _ p.2) (sub_add_cancel ..).ge
    ((divide_relax ..).trans hg.symm)

end

end Sat

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
