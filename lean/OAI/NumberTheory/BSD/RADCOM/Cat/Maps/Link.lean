module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Ob Arr

attribute [wt] src_arr tgt_arr dom_zero dom_plus src_addator tgt_addator
  zero_iso iso_arr iso_addator ob_zero ob_plus Link.dom Link.isIso
  inclusion_dom comp_dom
attribute [wt 1200] inclusion_ob comp_ob
attribute [wt 100] dom_all

variable {C D : Sheet} (F : C.Map D)
variable {f g : C.Arr}

namespace Link
variable {F}

@[simp, wt] theorem src_iso (l : F.Link) : l.iso.src = F.ob l.src := l.iso_on.src
@[simp, wt] theorem tgt_iso (l : F.Link) : l.iso.tgt = l.tgt := l.iso_on.tgt

@[ext] theorem ext {l m : F.Link} (h : l.src = m.src) (e : l.iso = m.iso) : l = m := by
  have k : l.tgt = m.tgt := by simpa using congrArg Arr.tgt e
  cases l; cases m
  cases h; cases k; cases e
  rfl

/-- Transport of arrows. -/
def arr (l m : F.Link) (f : C.Arr) : D.Arr :=
  m.iso ⊚ F.arr f ⊚ l.iso.inv

@[simp, wt] theorem src_arr (l m : F.Link) (f : C.Arr) :
    (l.arr m f).src = l.tgt := by simp [arr]
@[simp, wt] theorem tgt_arr (l m : F.Link) (f : C.Arr) :
    (l.arr m f).tgt = m.tgt := by simp [arr]
theorem arr_on (l m : F.Link) (f : C.Arr) : l.arr m f :ₒ l.tgt ⟶ m.tgt := by simp

theorem arr_iso (l m : F.Link) (h : f.src = l.src) :
    l.arr m f ⊚ l.iso = m.iso ⊚ F.arr f := by
  rwₒ [arr, comp_assoc, comp_assoc, l.isIso.inv_comp, comp_id]

/-- Characterize transport by a commuting square. -/
theorem arr_eq (l m : F.Link) (h : f.src = l.src)
    {g : D.Arr} (k : g.src = l.tgt)
    (e : g ⊚ l.iso = m.iso ⊚ F.arr f) : l.arr m f = g := by
  apply l.isIso.epi.cancel (by wt) (by wt)
  rwₒ [arr_iso, e]

@[simp] theorem arr_zero (l m : F.Link) :
    l.arr m (l.src.zero m.src) = l.tgt.zero m.tgt := by
  simp [arr, F.arr_zero l.dom m.dom]

@[simp] theorem arr_id (l : F.Link) :
    l.arr l l.src.id = l.tgt.id := by
  rwₒ [arr, F.arr_id, id_comp, l.isIso.comp_inv, tgt_iso]

theorem arr_id_of (l : F.Link) {X} (h : X = l.src) :
    l.arr l X.id = l.tgt.id := h ▸ arr_id _
theorem arr_zero_of (l m : F.Link) {X Y} (h : X = l.src) (k : Y = m.src) :
    l.arr m (X.zero Y) = l.tgt.zero m.tgt := by subst X Y; exact arr_zero ..

theorem arr_comp (l m n : F.Link) (hf : f :ₒ l.src ⟶ m.src) (hg : g :ₒ m.src ⟶ n.src) :
    l.arr n (g ⊚ f) = m.arr n g ⊚ l.arr m f := by
  apply arr_eq _ _ (by wt) (by wt)
  rwₒ [comp_assoc, arr_iso, ← comp_assoc, arr_iso, comp_assoc, F.arr_comp]

theorem arr_add (l m : F.Link) (hf : f :ₒ l.src ⟶ m.src) (hg : g :ₒ l.src ⟶ m.src) :
    l.arr m (f + g) = l.arr m f + l.arr m g := by
  apply arr_eq _ _ (by wt) (by wt)
  rwₒ [add_comp, arr_iso, arr_iso, F.arr_add, comp_add]

theorem arr_neg (l m : F.Link) (hf : f :ₒ l.src ⟶ m.src) :
    l.arr m (-f) = -l.arr m f := by
  rwₒ [arr, arr, F.arr_neg, neg_comp, comp_neg]

theorem arr_sub (l m : F.Link) (hf : f :ₒ l.src ⟶ m.src) (hg : g :ₒ l.src ⟶ m.src) :
    l.arr m (f - g) = l.arr m f - l.arr m g := by
  change l.arr m (f + -g) = l.arr m f + -l.arr m g
  rwₒ [arr_add, arr_neg]

@[wt] theorem iso_arr (l m : F.Link) (hf : f :ₒ l.src ⟶ m.src) (i : f.Iso) :
    (l.arr m f).Iso := by
  unfold arr
  wt

theorem arr_inv (l m : F.Link) (hf : f :ₒ l.src ⟶ m.src) (i : f.Iso) :
    m.arr l f.inv = (l.arr m f).inv := by
  rwₒ [arr, arr, F.arr_inv, inv_comp_eq, inv_comp_eq, l.isIso.inv_inv, comp_assoc]

/-- Canonical comparison through a common source. -/
def cmp (l m : F.Link) : D.Arr := m.iso ⊚ l.iso.inv
@[simp, wt] theorem src_cmp (l m : F.Link) : (l.cmp m).src = l.tgt := by simp [cmp]
@[simp, wt] theorem tgt_cmp (l m : F.Link) : (l.cmp m).tgt = m.tgt := by simp [cmp]
@[wt] theorem iso_cmp (l m : F.Link) (h : l.src = m.src) : (l.cmp m).Iso := by
  unfold cmp; wt
theorem cmp_iso (l m : F.Link) (h : l.src = m.src) :
    l.cmp m ⊚ l.iso = m.iso := by
  rwₒ [cmp, comp_assoc, l.isIso.inv_comp, comp_id]
theorem arr_id_cmp (l m : F.Link) {X} (h : X = l.src) :
    l.arr m X.id = l.cmp m := by
  rwₒ [arr, F.arr_id, id_comp, cmp]
@[simp] theorem cmp_self (l : F.Link) : l.cmp l = l.tgt.id := by
  rw [cmp, l.isIso.comp_inv, tgt_iso]
theorem cmp_cmp (l m n : F.Link) (h : l.src = m.src) :
    m.cmp n ⊚ l.cmp m = l.cmp n := by
  unfold cmp
  rwₒ [comp_assoc, ← comp_assoc m.iso.inv, m.isIso.inv_comp, id_comp]
theorem inv_cmp (l m : F.Link) (h : l.src = m.src) :
    (l.cmp m).inv = m.cmp l := by
  rwₒ [cmp, inv_comp_eq, l.isIso.inv_inv, cmp]

theorem cmp_arr (l m n : F.Link) (h : f.tgt = m.src) :
    m.cmp n ⊚ l.arr m f = l.arr n f := by
  rwₒ [cmp, arr, comp_assoc, ← comp_assoc m.iso.inv, m.isIso.inv_comp, id_comp, arr]
theorem arr_cmp (l m n : F.Link) (h : l.src = m.src) (f : C.Arr) :
    m.arr n f ⊚ l.cmp m = l.arr n f := by
  rwₒ [arr, cmp, comp_assoc, comp_assoc, ← comp_assoc m.iso.inv,
    m.isIso.inv_comp, id_comp, arr]

theorem eq_of_cmp {l m : F.Link} (h : l.src = m.src) (e : l.cmp m = l.tgt.id) :
    l = m := by
  apply ext h
  have k := l.cmp_iso m h
  rwa [e, id_comp (tgt_iso l)] at k

end Link

instance : Zero F.Link :=
  ⟨⟨0, 0, F.dom_zero, (F.ob 0).zero 0, by wt, F.zero_iso⟩⟩
instance : Inhabited F.Link := ⟨0⟩

@[simp, wt] theorem Link.src_zero : (0 : F.Link).src = 0 := rfl
@[simp, wt] theorem Link.tgt_zero : (0 : F.Link).tgt = 0 := rfl
theorem Link.iso_zero : (0 : F.Link).iso = (F.ob 0).zero 0 := rfl

open Classical in
/-- Link from data; junk outside domain or typing. -/
def linkOf (X : C.Ob) (Y : D.Ob) (i : D.Arr) : F.Link :=
  if h : F.Dom X ∧ (i :ₒ F.ob X ⟶ Y) ∧ i.Iso then
    ⟨X, Y, h.1, i, h.2.1, h.2.2⟩ else 0

/-- The canonical link. Junk outside domain. -/
def link (X : C.Ob) : F.Link := F.linkOf X (F.ob X) (F.ob X).id

section
variable {X Y : C.Ob} {Z : D.Ob} {i : D.Arr}

theorem linkOf_eq (d : F.Dom X) (h : i :ₒ F.ob X ⟶ Z) (u : i.Iso) :
    F.linkOf X Z i = ⟨X, Z, d, i, h, u⟩ := by
  unfold linkOf; exact dite_eq_left ⟨d, h, u⟩
@[wt] theorem src_linkOf (d : F.Dom X) (h : i :ₒ F.ob X ⟶ Z) (u : i.Iso) :
    (F.linkOf X Z i).src = X := by rw [F.linkOf_eq d h u]
@[simp, wt] theorem src_link (d : F.Dom X) :
    (F.link X).src = X := F.src_linkOf d (by wt) (by wt)
@[wt] theorem tgt_linkOf (d : F.Dom X) (h : i :ₒ F.ob X ⟶ Z) (u : i.Iso) :
    (F.linkOf X Z i).tgt = Z := by rw [F.linkOf_eq d h u]
@[simp, wt] theorem tgt_link (d : F.Dom X) :
    (F.link X).tgt = F.ob X := F.tgt_linkOf d (by wt) (by wt)
theorem iso_linkOf (d : F.Dom X) (h : i :ₒ F.ob X ⟶ Z) (u : i.Iso) :
    (F.linkOf X Z i).iso = i := by rw [F.linkOf_eq d h u]
@[simp] theorem iso_link (d : F.Dom X) :
    (F.link X).iso = (F.ob X).id := F.iso_linkOf d (by wt) (by wt)

theorem link_arr (h : f :ₒ X ⟶ Y) (d : F.Dom X) (e : F.Dom Y) :
    (F.link X).arr (F.link Y) f = F.arr f := by
  apply Link.arr_eq _ _ (by wt) (by wt)
  rwₒ [iso_link, iso_link, comp_id, id_comp]

@[simp] theorem link_cmp (l : F.Link) : (F.link l.src).cmp l = l.iso := by
  have h := Link.cmp_iso (F.link l.src) l (by wt)
  rwa [iso_link F l.dom, comp_id (by wt)] at h

theorem link_zero [F.StrictAdd] : F.link 0 = 0 := by
  apply Link.ext (by wt)
  rwₒ [iso_link, Link.iso_zero, ob_zero]
  refine Arr.ext rfl rfl (fun x => ?_)
  simpa using (0 : D.Ob).id_mem x

end

variable {F}
namespace Link

/-- Identify links by transport of an arrow, monic on the target side. -/
theorem ext_mono {l m n : F.Link} (h : l.src = m.src)
    (e : l.arr n f = m.arr n f) (u : (m.arr n f).Mono) : l = m := by
  have k : l.tgt = m.tgt := by simpa using congrArg Arr.src e
  apply eq_of_cmp h
  apply u.cancel (by wt) (by wt)
  rwₒ [comp_id, arr_cmp, e]

/-- Identify links by transport of an arrow, epic on the target side. -/
theorem ext_epi {l m n : F.Link} (h : l.src = m.src) (t : f.tgt = m.src)
    (e : n.arr l f = n.arr m f) (u : (n.arr m f).Epi) : l = m := by
  have k : l.tgt = m.tgt := by simpa using congrArg Arr.tgt e
  apply Eq.symm
  apply eq_of_cmp h.symm
  apply u.cancel (by wt) (by wt)
  rwₒ [id_comp, cmp_arr, e]

theorem ext_zero {l m : F.Link} (h : l.src = m.src) (k : l.tgt = m.tgt)
    (z : l.tgt.full = ⊥) : l = m := by
  refine ext h (Arr.ext (by wt) (by wt) fun x => ?_)
  have a := l.iso_on.apply_mem x
  have b := m.iso_on.apply_mem x
  rw [← k] at b
  rw [z, Cut.mem_bot] at a b
  exact a.trans b.symm

theorem eq_zero {l : F.Link} (h : l.src = 0) (k : l.tgt = 0) : l = 0 :=
  ext_zero (by wt) (by wt) (by simp [k])

/-- Relink along isomorphisms on both sides. -/
def step (l : F.Link) (f : C.Arr) (g : D.Arr) : F.Link :=
  F.linkOf f.tgt g.tgt (g ⊚ l.iso ⊚ (F.arr f).inv)

section
variable (l : F.Link) {g : D.Arr} (hf : f.src = l.src) (hg : g.src = l.tgt)
    (i : f.Iso) (j : g.Iso)
include hf hg i j

@[wt] theorem src_step : (l.step f g).src = f.tgt :=
  F.src_linkOf (F.dom_iso i (by wt)) (by wt) (by wt)
@[wt] theorem tgt_step : (l.step f g).tgt = g.tgt :=
  F.tgt_linkOf (F.dom_iso i (by wt)) (by wt) (by wt)
theorem iso_step : (l.step f g).iso = g ⊚ l.iso ⊚ (F.arr f).inv :=
  F.iso_linkOf (F.dom_iso i (by wt)) (by wt) (by wt)
theorem arr_step : l.arr (l.step f g) f = g := by
  apply arr_eq _ _ hf hg
  rwₒ [iso_step, comp_assoc, comp_assoc, Iso.inv_comp, comp_id]
end

instance : HasPlus F.Link :=
  ⟨fun l m => ⟨l.src ⊞ m.src, l.tgt ⊞ m.tgt, by wt,
    (l.iso ⊞ m.iso) ⊚ F.addator l.src m.src, by wt, by wt⟩⟩

@[simp, wt] theorem src_plus (l m : F.Link) : (l ⊞ m).src = l.src ⊞ m.src := rfl
@[simp, wt] theorem tgt_plus (l m : F.Link) : (l ⊞ m).tgt = l.tgt ⊞ m.tgt := rfl
theorem iso_plus (l m : F.Link) :
    (l ⊞ m).iso = (l.iso ⊞ m.iso) ⊚ F.addator l.src m.src := rfl

@[simp] theorem arr_fst (l m : F.Link) :
    (l ⊞ m).arr l (l.src.fst m.src) = l.tgt.fst m.tgt := by
  apply arr_eq _ _ (by wt) (by wt)
  rwₒ [iso_plus, ← comp_assoc, fst_plus, comp_assoc, src_iso, src_iso, fst_addator]

@[simp] theorem arr_snd (l m : F.Link) :
    (l ⊞ m).arr m (l.src.snd m.src) = l.tgt.snd m.tgt := by
  apply arr_eq _ _ (by wt) (by wt)
  rwₒ [iso_plus, ← comp_assoc, snd_plus, comp_assoc, src_iso, src_iso, snd_addator]

@[simp] theorem arr_inl (l m : F.Link) :
    l.arr (l ⊞ m) (l.src.inl m.src) = l.tgt.inl m.tgt := by
  apply arr_eq _ _ (by wt) (by wt)
  rwₒ [iso_plus, comp_assoc, addator_inl, plus_inl, tgt_iso, tgt_iso]

@[simp] theorem arr_inr (l m : F.Link) :
    m.arr (l ⊞ m) (l.src.inr m.src) = l.tgt.inr m.tgt := by
  apply arr_eq _ _ (by wt) (by wt)
  rwₒ [iso_plus, comp_assoc, addator_inr, plus_inr, tgt_iso, tgt_iso]

variable {X Y : C.Ob}
theorem arr_fst_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    (l ⊞ m).arr l (X.fst Y) = l.tgt.fst m.tgt := by subst X Y; exact arr_fst l m
theorem arr_snd_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    (l ⊞ m).arr m (X.snd Y) = l.tgt.snd m.tgt := by subst X Y; exact arr_snd l m
theorem arr_inl_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    l.arr (l ⊞ m) (X.inl Y) = l.tgt.inl m.tgt := by subst X Y; exact arr_inl l m
theorem arr_inr_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    m.arr (l ⊞ m) (X.inr Y) = l.tgt.inr m.tgt := by subst X Y; exact arr_inr l m

theorem arr_pair (l m n : F.Link) (hf : f :ₒ l.src ⟶ m.src) (hg : g :ₒ l.src ⟶ n.src) :
    l.arr (m ⊞ n) (f.pair g) = (l.arr m f).pair (l.arr n g) := by
  rwₒ [pair, arr_add, arr_comp _ m, arr_comp _ n, arr_inl_of, arr_inr_of,
    pair, tgt_arr, tgt_arr]

theorem arr_copair (l m n : F.Link) (hf : f :ₒ l.src ⟶ n.src) (hg : g :ₒ m.src ⟶ n.src) :
    (l ⊞ m).arr n (f.copair g) = (l.arr n f).copair (m.arr n g) := by
  rwₒ [copair, arr_add, arr_comp _ l, arr_comp _ m, arr_fst_of, arr_snd_of,
    copair, src_arr, src_arr]

theorem arr_plus (l m n p : F.Link)
    (hf : f :ₒ l.src ⟶ n.src) (hg : g :ₒ m.src ⟶ p.src) :
    (l ⊞ m).arr (n ⊞ p) (f ⊞ g) = l.arr n f ⊞ m.arr p g := by
  rwₒ [plus_eq_pair f, arr_pair, arr_comp _ l, arr_comp _ m, arr_fst_of, arr_snd_of,
    plus_eq_pair (l.arr n f), src_arr, src_arr]

theorem cmp_plus (l m n p : F.Link) (h : l.src = n.src) (k : m.src = p.src) :
    (l ⊞ m).cmp (n ⊞ p) = l.cmp n ⊞ m.cmp p := by
  rwₒ [← arr_id_cmp _ _ rfl, src_plus, ← id_plus_id, arr_plus, arr_id_cmp, arr_id_cmp]

theorem eq_plus {l m n : F.Link} (h : n.src = l.src ⊞ m.src)
    (fst : n.arr l (l.src.fst m.src) = l.tgt.fst m.tgt)
    (snd : n.arr m (l.src.snd m.src) = l.tgt.snd m.tgt) : n = l ⊞ m := by
  have k : n.tgt = l.tgt ⊞ m.tgt := by simpa using congrArg Arr.src fst
  apply eq_of_cmp (by wt)
  apply tgt_plus_ext (X := l.tgt) (Y := m.tgt) (by wt) (by wt)
  · rwₒ [comp_id, ← arr_fst, arr_cmp, fst, arr_fst]
  · rwₒ [comp_id, ← arr_snd, arr_cmp, snd, arr_snd]

end Link

variable (F)
variable {X Y : C.Ob}

theorem iso_plus_link (d : F.Dom X) (e : F.Dom Y) :
    (F.link X ⊞ F.link Y).iso = F.addator X Y := by
  rwₒ [Link.iso_plus, iso_link, iso_link, id_plus_id, id_comp, src_link, src_link]

theorem link_plus [F.StrictAdd] (d : F.Dom X) (e : F.Dom Y) :
    F.link (X ⊞ Y) = F.link X ⊞ F.link Y := by
  apply Link.ext (by wt)
  rwₒ [iso_link, iso_plus_link, addator_eq_id, ob_plus]

theorem addator_pair (h : f.src = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    F.addator f.tgt g.tgt ⊚ F.arr (f.pair g) = (F.arr f).pair (F.arr g) := by
  have s := Link.arr_iso (F.link f.src) (F.link f.tgt ⊞ F.link g.tgt)
    (f := f.pair g) (by wt)
  rwₒ [Link.arr_pair, link_arr, link_arr, iso_link, comp_id, iso_plus_link] at s
  exact s.symm

theorem copair_addator (h : f.tgt = g.tgt)
    (d : F.Dom f.src) (e : F.Dom g.src) (k : F.Dom f.tgt) :
    (F.arr f).copair (F.arr g) ⊚ F.addator f.src g.src = F.arr (f.copair g) := by
  have s := Link.arr_iso (F.link f.src ⊞ F.link g.src) (F.link f.tgt)
    (f := f.copair g) (by wt)
  rwₒ [Link.arr_copair, link_arr, link_arr, iso_link, id_comp, iso_plus_link] at s
  exact s

theorem addator_plus
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (j : F.Dom g.tgt) :
    F.addator f.tgt g.tgt ⊚ F.arr (f ⊞ g) =
      (F.arr f ⊞ F.arr g) ⊚ F.addator f.src g.src := by
  have s := Link.arr_iso (F.link f.src ⊞ F.link g.src) (F.link f.tgt ⊞ F.link g.tgt)
    (f := f ⊞ g) (by wt)
  rwₒ [Link.arr_plus, link_arr, link_arr, iso_plus_link, iso_plus_link] at s
  exact s.symm

variable [F.StrictAdd]

theorem arr_pair (h : f.src = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    F.arr (f.pair g) = (F.arr f).pair (F.arr g) := by
  rwₒ [← addator_pair, addator_eq_id, id_comp]

theorem arr_copair (h : f.tgt = g.tgt)
    (d : F.Dom f.src) (e : F.Dom g.src) (k : F.Dom f.tgt) :
    F.arr (f.copair g) = (F.arr f).copair (F.arr g) := by
  rwₒ [← copair_addator, addator_eq_id, comp_id]

theorem arr_plus
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (j : F.Dom g.tgt) :
    F.arr (f ⊞ g) = F.arr f ⊞ F.arr g := by
  have h := F.addator_plus d e k j
  rwₒ [addator_eq_id, addator_eq_id, id_comp, comp_id] at h
  exact h

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
