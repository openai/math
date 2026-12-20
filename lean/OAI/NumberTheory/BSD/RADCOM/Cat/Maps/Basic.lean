module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Factor

/-!
# Additive maps and their composition

Basic API; identity and composition of additive maps.
PP and other structures handled separately.
Includes direct sum comparison `F.addator`.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open Ob Arr
variable {C D E : Sheet}

namespace Map
variable (F : C.Map D)
variable {X Y : C.Ob} {f g : C.Arr}

attribute [simp] src_arr tgt_arr dom_zero

@[simp low] theorem dom_all [F.Total] (X) : F.Dom X := Total.all X

theorem arr_on (h : f :ₒ X ⟶ Y) : F.arr f :ₒ F.ob X ⟶ F.ob Y := by
  simp [h.src, h.tgt]

theorem arr_par (h : f.Par g) : (F.arr f).Par (F.arr g) := by
  simp [h.src, h.tgt]

theorem arr_id (d : F.Dom X) : F.arr X.id = (F.ob X).id := F.arr_id' X d

theorem arr_add (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (f + g) = F.arr f + F.arr g := F.arr_add' f g p d e

theorem arr_comp (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    F.arr (g ⊚ f) = F.arr g ⊚ F.arr f := F.arr_comp' g f m d e k

theorem arr_zero (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
  refine Arr.ext (by simp) (by simp) (fun x => ?_)
  have h := congr_apply (F.arr_add (Par.refl (X.zero Y)) d e) x
  rw [add_zero_arr, add_apply (Par.refl _)] at h
  simpa using h.symm

theorem arr_neg (d : F.Dom f.src) (e : F.Dom f.tgt) : F.arr (-f) = -F.arr f := by
  refine Arr.ext (by simp) (by simp) (fun x => ?_)
  have p : f.Par (-f) := by simp
  have h := congr_apply (F.arr_add p d e) x
  rw [add_neg_arr, arr_zero F d e, zero_apply, add_apply (F.arr_par p)] at h
  rw [neg_apply]
  exact neg_eq_of_add_eq_zero_right h.symm |>.symm

theorem arr_sub (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (f - g) = F.arr f - F.arr g := by
  change F.arr (f + -g) = F.arr f + -F.arr g
  rw [F.arr_add (by simp [p.src, p.tgt]) d e,
      F.arr_neg (p.src ▸ d) (p.tgt ▸ e)]

theorem dom_iso_iff (i : f.Iso) : F.Dom f.src ↔ F.Dom f.tgt :=
  ⟨F.dom_iso i, by simpa using F.dom_iso i.inv⟩

theorem iso_arr (i : f.Iso) (d : F.Dom f.src) : (F.arr f).Iso := by
  have e := F.dom_iso i d
  refine ⟨mono_of_left_inv (g := F.arr f.inv) ?_, epi_of_right_inv (g := F.arr f.inv) ?_⟩
  · rw [← arr_comp, i.inv_comp, arr_id F d, src_arr] <;> simp [d, e]
  · rw [← arr_comp, i.comp_inv, arr_id F e, tgt_arr] <;> simp [d, e]

theorem arr_inv (i : f.Iso) (d : F.Dom f.src) :
    F.arr f.inv = (F.arr f).inv := by
  have e := F.dom_iso i d
  refine ((F.iso_arr i d).inv_eq_of_left (by simp) ?_).symm
  rw [← arr_comp, i.inv_comp, arr_id F d, src_arr] <;> simp [d, e]

theorem full_ob_zero : (F.ob 0).full = ⊥ := by
  have h : (0 : C.Ob).id = (0 : C.Ob).zero 0 := by
    refine Arr.ext rfl rfl (fun x => ?_)
    simpa using (0 : C.Ob).id_mem x
  have k := congrArg F.arr h
  rw [arr_id F F.dom_zero, arr_zero F F.dom_zero F.dom_zero] at k
  apply le_bot_iff.mp
  intro x hx
  rw [← id_apply hx, k]
  simp

theorem zero_iso : ((F.ob 0).zero 0).Iso := by
  constructor
  · rw [mono_iff]; simp [full_ob_zero]
  · rw [epi_iff]; simp [full_ob_zero]

/-- Direct sum comparison isomorphism. -/
def addator (X Y : C.Ob) : D.Arr :=
  (F.arr (X.fst Y)).pair (F.arr (X.snd Y))

@[simp] theorem src_addator (X Y) : (F.addator X Y).src = F.ob (X ⊞ Y) := by
  simp [addator]
@[simp] theorem tgt_addator (X Y) : (F.addator X Y).tgt = F.ob X ⊞ F.ob Y := by
  simp [addator]
@[simp] theorem fst_addator (X Y) :
    (F.ob X).fst (F.ob Y) ⊚ F.addator X Y = F.arr (X.fst Y) := by simp [addator]
@[simp] theorem snd_addator (X Y) :
    (F.ob X).snd (F.ob Y) ⊚ F.addator X Y = F.arr (X.snd Y) := by simp [addator]

theorem addator_inl (d : F.Dom X) (e : F.Dom Y) :
    F.addator X Y ⊚ F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) := by
  refine tgt_plus_ext ?_ rfl ?_ ?_
  · simp
  · rw [← comp_assoc, fst_addator, ← arr_comp, fst_inl, arr_id, fst_inl] <;>
      simp [d, F.dom_plus d e]
  · rw [← comp_assoc, snd_addator, ← arr_comp, snd_inl, arr_zero, snd_inl] <;>
      simp [d, e, F.dom_plus d e]

theorem addator_inr (d : F.Dom X) (e : F.Dom Y) :
    F.addator X Y ⊚ F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) := by
  refine tgt_plus_ext ?_ rfl ?_ ?_
  · simp
  · rw [← comp_assoc, fst_addator, ← arr_comp, fst_inr, arr_zero, fst_inr] <;>
      simp [d, e, F.dom_plus d e]
  · rw [← comp_assoc, snd_addator, ← arr_comp, snd_inr, arr_id, snd_inr] <;>
      simp [e, F.dom_plus d e]

theorem iso_addator (d : F.Dom X) (e : F.Dom Y) : (F.addator X Y).Iso := by
  let g := (F.arr (X.inl Y)).copair (F.arr (X.inr Y))
  refine ⟨mono_of_left_inv (g := g) ?_, epi_of_right_inv (g := g) ?_⟩
  · rw [src_addator]
    unfold g addator
    rw [copair_pair, ← arr_comp, ← arr_comp, ← arr_add, inl_fst_add_inr_snd, arr_id] <;>
      simp [d, e, F.dom_plus d e]
  · rw [tgt_addator]
    unfold g
    rw [comp_copair _ (by simp), addator_inl F d e, addator_inr F d e, copair_inl_inr]

section StrictAdd
variable [F.StrictAdd]
theorem ob_zero : F.ob 0 = 0 := StrictAdd.zero
theorem arr_fst (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.fst Y) = (F.ob X).fst (F.ob Y) := StrictAdd.fst X Y d e
theorem arr_snd (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.snd Y) = (F.ob X).snd (F.ob Y) := StrictAdd.snd X Y d e
theorem addator_eq_id (d : F.Dom X) (e : F.Dom Y) :
    F.addator X Y = (F.ob X ⊞ F.ob Y).id := by
  rw [addator, arr_fst F d e, arr_snd F d e, pair_fst_snd_id]
theorem ob_plus (d : F.Dom X) (e : F.Dom Y) :
    F.ob (X ⊞ Y) = F.ob X ⊞ F.ob Y := by
  simpa using congrArg Arr.src (F.arr_fst d e)
theorem arr_inl (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) := by
  simpa [addator_eq_id F d e, ob_plus F d e] using F.addator_inl d e
theorem arr_inr (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) := by
  simpa [addator_eq_id F d e, ob_plus F d e] using F.addator_inr d e
end StrictAdd

end Map

/-- Predicate defining an additive subcategory. -/
class AdditiveDomain (P : C.Ob → Prop) : Prop where
  zero : P 0
  plus {X Y} : P X → P Y → P (X ⊞ Y)
  iso {f : C.Arr} : f.Iso → P f.src → P f.tgt

instance (F : C.Map D) : AdditiveDomain F.Dom :=
  ⟨F.dom_zero, F.dom_plus, F.dom_iso⟩
instance : AdditiveDomain (C := C) (fun _ => True) :=
  ⟨trivial, fun _ _ => trivial, fun _ _ => trivial⟩

namespace Map
section
variable (P : C.Ob → Prop) [AdditiveDomain P]

/-- Partial identity on an additive subcategory. -/
def inclusion : C.Map C where
  Dom := P
  dom_zero := AdditiveDomain.zero
  dom_plus := AdditiveDomain.plus
  dom_iso := AdditiveDomain.iso
  ob X := X
  arr f := f
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' _ _ _ _ _ := rfl
  arr_comp' _ _ _ _ _ _ := rfl

@[simp] theorem inclusion_dom (X) : (inclusion P).Dom X ↔ P X := Iff.rfl
@[simp] theorem inclusion_ob (X) : (inclusion P).ob X = X := rfl
@[simp] theorem inclusion_arr (f) : (inclusion P).arr f = f := rfl
instance : (inclusion P).StrictAdd where
  zero := rfl
  fst _ _ _ _ := rfl
  snd _ _ _ _ := rfl
end

/-- Partial identity on the domain. -/
abbrev incl (F : C.Map D) : C.Map C := inclusion F.Dom

end Map

/-- Identity map. -/
abbrev idMap (C : Sheet) : C.Map C := Map.inclusion (fun _ => True)
instance : C.idMap.Total := ⟨fun _ => trivial⟩

namespace Map
variable (G : D.Map E) (F : C.Map D)

/-- Composition, on the natural domain. -/
def comp : C.Map E where
  Dom X := F.Dom X ∧ G.Dom (F.ob X)
  dom_zero := by
    refine ⟨F.dom_zero, ?_⟩
    simpa using (G.dom_iso_iff F.zero_iso).mpr G.dom_zero
  dom_plus d e := by
    refine ⟨F.dom_plus d.1 e.1, ?_⟩
    have h := G.dom_iso_iff (F.iso_addator d.1 e.1)
    rw [src_addator, tgt_addator] at h
    exact h.mpr (G.dom_plus d.2 e.2)
  dom_iso i d := by
    refine ⟨F.dom_iso i d.1, ?_⟩
    have h := G.dom_iso (F.iso_arr i d.1)
    rw [src_arr, tgt_arr] at h
    exact h d.2
  ob X := G.ob (F.ob X)
  arr f := G.arr (F.arr f)
  src_arr _ := by simp
  tgt_arr _ := by simp
  arr_id' _ d := by rw [F.arr_id d.1, G.arr_id d.2]
  arr_add' _ _ p d e := by
    rw [F.arr_add p d.1 e.1, G.arr_add (F.arr_par p)] <;> simp [d.2, e.2]
  arr_comp' _ _ m d e k := by
    rw [F.arr_comp m d.1 e.1 k.1, G.arr_comp (by simp [m])] <;>
      simp [d.2, e.2, k.2]

@[simp] theorem comp_dom (X) : (G.comp F).Dom X ↔ F.Dom X ∧ G.Dom (F.ob X) := Iff.rfl
@[simp] theorem comp_ob (X) : (G.comp F).ob X = G.ob (F.ob X) := rfl
@[simp] theorem comp_arr (f) : (G.comp F).arr f = G.arr (F.arr f) := rfl

theorem comp_addator {X Y} (d : (G.comp F).Dom X) (e : (G.comp F).Dom Y) :
    (G.comp F).addator X Y =
      G.addator (F.ob X) (F.ob Y) ⊚ G.arr (F.addator X Y) := by
  refine tgt_plus_ext (tgt_addator ..) (by simp) ?_ ?_
  · rw [fst_addator, comp_arr, ← comp_assoc]
    simp only [comp_ob]
    rw [fst_addator, ← arr_comp, fst_addator] <;>
      simp [((G.comp F).dom_plus d e).2, G.dom_plus d.2 e.2, d.2]
  · rw [snd_addator, comp_arr, ← comp_assoc]
    simp only [comp_ob]
    rw [snd_addator, ← arr_comp, snd_addator] <;>
      simp [((G.comp F).dom_plus d e).2, G.dom_plus d.2 e.2, e.2]

instance [F.Total] [G.Total] : (G.comp F).Total := ⟨by simp⟩

instance [F.StrictAdd] [G.StrictAdd] : (G.comp F).StrictAdd where
  zero := by simp [ob_zero]
  fst _ _ d e := by
    rw [comp_arr, F.arr_fst d.1 e.1, G.arr_fst d.2 e.2]
    rfl
  snd _ _ d e := by
    rw [comp_arr, F.arr_snd d.1 e.1, G.arr_snd d.2 e.2]
    rfl

end Map

end OAI.NumberTheory.BSD.RADCOM.Sheet
