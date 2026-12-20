module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Sum

/-! Finite biproduct API. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical

open Ob Arr Cut
namespace Stack

theorem pack_eq [Fintype ι] (s : C.Stack ι) (x : ι → C.El) :
    s.pack x = ∑ i, s.inc i (x i) := by
  unfold pack
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]

section
variable [Finite ι] [Finite κ]
variable (s t u : C.Stack ι)
variable {X Y : C.Ob} {f g : ι → C.Arr} {x y : C.El} {a b : C.Arr}
@[simp] theorem src_inc (i : ι) :
    (s.inc i).src = s.part i := (s.inc_on i).src
@[simp] theorem tgt_inc (i : ι) :
    (s.inc i).tgt = s.total := (s.inc_on i).tgt
@[simp] theorem src_pr (i : ι) :
    (s.pr i).src = s.total := (s.pr_on i).src
@[simp] theorem tgt_pr (i : ι) :
    (s.pr i).tgt = s.part i := (s.pr_on i).tgt
@[simp] theorem src_lift (X : C.Ob) (f : ι → C.Arr) :
    (s.lift X f).src = X := rfl
@[simp] theorem tgt_lift (X : C.Ob) (f : ι → C.Arr) :
    (s.lift X f).tgt = s.total := rfl
theorem lift_on (X : C.Ob) (f : ι → C.Arr) :
    s.lift X f :ₒ X ⟶ s.total := ⟨rfl,rfl⟩

@[simp] theorem src_desc (X : C.Ob) (f : ι → C.Arr) :
    (s.desc X f).src = s.total := rfl
@[simp] theorem tgt_desc (X : C.Ob) (f : ι → C.Arr) :
    (s.desc X f).tgt = X := rfl
theorem desc_on (X : C.Ob) (f : ι → C.Arr) :
    s.desc X f :ₒ s.total ⟶ X := ⟨rfl,rfl⟩

@[simp] theorem src_diag (f : ι → C.Arr) :
    (s.diag t f).src = s.total := rfl
@[simp] theorem tgt_diag (f : ι → C.Arr) :
    (s.diag t f).tgt = t.total := rfl
theorem diag_on (f : ι → C.Arr) :
    s.diag t f :ₒ s.total ⟶ t.total := ⟨rfl,rfl⟩

@[simp] theorem src_mat (v : C.Stack κ) (M : κ → ι → C.Arr) :
    (s.mat v M).src = s.total := rfl
@[simp] theorem tgt_mat (v : C.Stack κ) (M : κ → ι → C.Arr) :
    (s.mat v M).tgt = v.total := rfl
theorem mat_on (v : C.Stack κ) (M : κ → ι → C.Arr) :
    s.mat v M :ₒ s.total ⟶ v.total := ⟨rfl,rfl⟩

theorem inc_mem (i : ι) (x : C.El) : s.inc i x ∈ s.total.full :=
  (s.inc_on i).apply_mem x

theorem pr_mem (i : ι) (x : C.El) : s.pr i x ∈ (s.part i).full :=
  (s.pr_on i).apply_mem x

theorem pack_mem (x : ι → C.El) : s.pack x ∈ s.total.full := by
  let := Fintype.ofFinite ι
  rw [pack_eq]
  exact s.total.full.sum_mem fun i _ => s.inc_mem i _

@[simp] theorem pr_inc_same (i : ι) (x : C.El) :
    s.pr i (s.inc i x) = (s.part i).id x :=
  congr_apply (s.pr_inc i) x

theorem pr_inc_apply_ne {i j : ι} (h : i ≠ j) (x : C.El) :
    s.pr i (s.inc j x) = 0 := by rw [pr_inc_apply, ite_eq_right h]

@[simp] theorem pr_pack (i : ι) (x : ι → C.El) :
    s.pr i (s.pack x) = (s.part i).id (x i) := by
  let := Fintype.ofFinite ι
  rw [pack_eq, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), pr_inc_same]
  intro j _ h
  rw [pr_inc_apply_ne _ h.symm]

theorem pr_pack_of_mem {x : ι → C.El} (hx : ∀ i, x i ∈ (s.part i).full) (i : ι) :
    s.pr i (s.pack x) = x i := by rw [pr_pack, id_apply (hx i)]

@[simp] theorem pack_pr (x : C.El) :
    s.pack (fun i => s.pr i x) = s.total.id x := by
  let := Fintype.ofFinite ι
  rw [pack_eq, sum_inc_pr_apply]

theorem pack_pr_of_mem (hx : x ∈ s.total.full) :
    s.pack (fun i => s.pr i x) = x := by rw [pack_pr, id_apply hx]

theorem el_ext (hx : x ∈ s.total.full) (hy : y ∈ s.total.full)
    (eq : ∀ i, s.pr i x = s.pr i y) : x = y := by
  rw [← s.pack_pr_of_mem hx, ← s.pack_pr_of_mem hy, funext eq]

@[simp] theorem pack_zero : s.pack (fun _ => 0) = 0 :=
  s.el_ext (s.pack_mem _) (Cut.zero_mem _) fun i => by simp

theorem pack_add (x y : ι → C.El) :
    s.pack (fun i => x i + y i) = s.pack x + s.pack y := by
  let := Fintype.ofFinite ι
  simp only [pack_eq, map_add, Finset.sum_add_distrib]

theorem pack_neg (x : ι → C.El) :
    s.pack (fun i => -x i) = -s.pack x := by
  let := Fintype.ofFinite ι
  simp only [pack_eq, map_neg, Finset.sum_neg_distrib]

theorem pack_sub (x y : ι → C.El) :
    s.pack (fun i => x i - y i) = s.pack x - s.pack y := by
  simp only [sub_eq_add_neg, pack_add, pack_neg]

theorem pr_ext (ha : a :ₒ X ⟶ s.total) (hb : b :ₒ X ⟶ s.total)
    (eq : ∀ i, s.pr i ⊚ a = s.pr i ⊚ b) : a = b :=
  ha.ext hb fun x _ => s.el_ext (ha.apply_mem x) (hb.apply_mem x)
    fun i => congr_apply (eq i) x

theorem inc_ext (ha : a :ₒ s.total ⟶ X) (hb : b :ₒ s.total ⟶ X)
    (eq : ∀ i, a ⊚ s.inc i = b ⊚ s.inc i) : a = b := by
  let := Fintype.ofFinite ι
  refine ha.ext hb fun x hx => ?_
  rw [← s.pack_pr_of_mem hx, pack_eq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => congr_apply (eq i) _

theorem block_ext (v : C.Stack κ) (ha : a :ₒ s.total ⟶ v.total)
    (hb : b :ₒ s.total ⟶ v.total)
    (eq : ∀ i j, v.pr i ⊚ a ⊚ s.inc j = v.pr i ⊚ b ⊚ s.inc j) : a = b :=
  s.inc_ext ha hb fun j =>
    v.pr_ext (ha.comp (s.inc_on j)) (hb.comp (s.inc_on j)) fun i => eq i j

/-! Vertical and horizontal stacking -/

theorem lift_apply' (X : C.Ob) (f : ι → C.Arr) (x : C.El) :
    s.lift X f x = s.pack fun i => f i (X.id x) := by
  let := Fintype.ofFinite ι
  simp [pack_eq, lift, sumAll_apply']

theorem lift_apply (hf : ∀ i, f i :ₒ X ⟶ s.part i) (x : C.El) :
    s.lift X f x = s.pack fun i => f i x := by
  rw [lift_apply']
  exact congrArg s.pack (funext fun i => apply_id (hf i).src x)

theorem pr_lift' (X : C.Ob) (f : ι → C.Arr) (i : ι) :
    s.pr i ⊚ s.lift X f = (s.part i).id ⊚ f i ⊚ X.id :=
  Arr.ext rfl (s.tgt_pr i) fun x => by simp [lift_apply']

theorem pr_lift (hf : ∀ i, f i :ₒ X ⟶ s.part i) (i : ι) :
    s.pr i ⊚ s.lift X f = f i := by
  rw [pr_lift', comp_id (hf i).src, id_comp (hf i).tgt]

theorem pr_lift_apply (hf : ∀ i, f i :ₒ X ⟶ s.part i) (i : ι) (x : C.El) :
    s.pr i (s.lift X f x) = f i x :=
  congr_apply (s.pr_lift hf i) x

end

variable {X Y : C.Ob} {f g : ι → C.Arr} {a : C.Arr}

theorem desc_apply' [Fintype ι] (s : C.Stack ι) (Y : C.Ob) (f : ι → C.Arr) (x : C.El) :
    s.desc Y f x = ∑ i, Y.id (f i (s.pr i x)) := by
  simp [desc, sumAll_apply']

theorem desc_apply [Fintype ι] (s : C.Stack ι) (hf : ∀ i, f i :ₒ s.part i ⟶ Y) (x : C.El) :
    s.desc Y f x = ∑ i, f i (s.pr i x) := by
  rw [desc_apply']
  exact Finset.sum_congr rfl fun i _ => id_apply_apply (hf i).tgt _

theorem desc_pack [Fintype ι] (s : C.Stack ι) (hf : ∀ i, f i :ₒ s.part i ⟶ Y) (x : ι → C.El) :
    s.desc Y f (s.pack x) = ∑ i, f i (x i) := by
  rw [desc_apply s hf]
  exact Finset.sum_congr rfl fun i _ => by rw [pr_pack, apply_id (hf i).src]

variable [Finite ι] (s t u : C.Stack ι)

theorem desc_inc' (Y : C.Ob) (f : ι → C.Arr) (i : ι) :
    s.desc Y f ⊚ s.inc i = Y.id ⊚ f i ⊚ (s.part i).id :=
  Arr.ext (s.src_inc i) rfl fun x => by
    let := Fintype.ofFinite ι
    rw [comp_apply, desc_apply', Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
      pr_inc_same]
    · rfl
    intro j _ h
    rw [pr_inc_apply_ne _ h, map_zero, map_zero]

theorem desc_inc (hf : ∀ i, f i :ₒ s.part i ⟶ Y) (i : ι) :
    s.desc Y f ⊚ s.inc i = f i := by
  rw [desc_inc', comp_id (hf i).src, id_comp (hf i).tgt]

theorem desc_inc_apply (hf : ∀ i, f i :ₒ s.part i ⟶ Y) (i : ι) (x : C.El) :
    s.desc Y f (s.inc i x) = f i x :=
  congr_apply (s.desc_inc hf i) x

theorem lift_comp (ha : a :ₒ Y ⟶ X) (f : ι → C.Arr) :
    s.lift X f ⊚ a = s.lift Y fun i => f i ⊚ a := by
  rw [lift, sumAll_comp _ ha]
  rfl

theorem comp_desc (ha : a :ₒ X ⟶ Y) (f : ι → C.Arr) :
    a ⊚ s.desc X f = s.desc Y fun i => a ⊚ f i := by
  rw [desc, comp_sumAll _ ha]
  rfl

@[simp] theorem lift_pr : s.lift s.total s.pr = s.total.id := s.sum_inc_pr

@[simp] theorem desc_inc_id : s.desc s.total s.inc = s.total.id := s.sum_inc_pr

theorem lift_pr_comp (ha : a :ₒ X ⟶ s.total) :
    s.lift X (fun i => s.pr i ⊚ a) = a := by
  rw [← lift_comp s ha, lift_pr, id_comp ha.tgt]

theorem desc_comp_inc (ha : a :ₒ s.total ⟶ Y) :
    s.desc Y (fun i => a ⊚ s.inc i) = a := by
  rw [← comp_desc s ha, desc_inc_id, comp_id ha.src]

theorem desc_lift (Y : C.Ob) (g : ι → C.Arr) (hf : ∀ i, f i :ₒ X ⟶ s.part i) :
    s.desc Y g ⊚ s.lift X f = X.sumAll Y fun i => g i ⊚ f i := by
  rw [desc, sumAll_comp _ (s.lift_on X f)]
  exact sumAll_congr _ _ fun i => by rw [comp_assoc, pr_lift s hf]

/-! Block diagonal -/

theorem diag_eq_lift (f : ι → C.Arr) :
    s.diag t f = t.lift s.total fun i => f i ⊚ s.pr i := rfl

theorem diag_eq_desc (f : ι → C.Arr) :
    s.diag t f = s.desc t.total fun i => t.inc i ⊚ f i := rfl

theorem diag_apply (f : ι → C.Arr) (x : C.El) :
    s.diag t f x = t.pack fun i => f i (s.pr i x) := by
  simp [diag_eq_lift, lift_apply']

theorem pr_diag (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) (i : ι) :
    t.pr i ⊚ s.diag t f = f i ⊚ s.pr i := by
  rw [diag_eq_lift, pr_lift]
  exact fun i => (hf i).comp (s.pr_on i)

theorem diag_inc (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) (i : ι) :
    s.diag t f ⊚ s.inc i = t.inc i ⊚ f i := by
  rw [diag_eq_desc, desc_inc]
  exact fun i => (t.inc_on i).comp (hf i)

theorem pr_diag_apply (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) (i : ι) (x : C.El) :
    t.pr i (s.diag t f x) = f i (s.pr i x) :=
  congr_apply (s.pr_diag t hf i) x

theorem diag_inc_apply (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) (i : ι) (x : C.El) :
    s.diag t f (s.inc i x) = t.inc i (f i x) :=
  congr_apply (s.diag_inc t hf i) x

theorem diag_pack (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) (x : ι → C.El) :
    s.diag t f (s.pack x) = t.pack fun i => f i (x i) := by
  rw [diag_apply]
  exact congrArg t.pack (funext fun i => by rw [pr_pack, apply_id (hf i).src])

theorem desc_diag (X : C.Ob) (g : ι → C.Arr)
    (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    t.desc X g ⊚ s.diag t f = s.desc X fun i => g i ⊚ f i := by
  rw [desc, sumAll_comp _ (s.diag_on t f), desc]
  exact sumAll_congr _ _ fun i => by rw [comp_assoc, pr_diag s t hf]; rfl

theorem diag_lift (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i)
    (X : C.Ob) (g : ι → C.Arr) :
    s.diag t f ⊚ s.lift X g = t.lift X fun i => f i ⊚ g i := by
  rw [lift, comp_sumAll _ (s.diag_on t f), lift]
  exact sumAll_congr _ _ fun i => by rw [← comp_assoc, diag_inc s t hf]; rfl

theorem diag_comp_diag (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i)
    (g : ι → C.Arr) :
    t.diag u g ⊚ s.diag t f = s.diag u fun i => g i ⊚ f i := by
  rw [diag_eq_desc, desc_diag s t _ _ hf]
  rfl

@[simp] theorem diag_id : (s.diag s fun i => (s.part i).id) = s.total.id :=
  Arr.ext rfl rfl fun x => by simp [diag_apply]

/-- Change of realization when parts coincide (only an iso under this condition). -/
def compare : C.Arr := s.diag t fun i => (s.part i).id

theorem compare_eq_desc : s.compare t = s.desc t.total t.inc :=
  Arr.ext rfl rfl fun x => by
    let := Fintype.ofFinite ι
    simp [compare, diag_apply, pack_eq, desc_apply']

theorem compare_eq_lift : s.compare t = t.lift s.total s.pr :=
  Arr.ext rfl rfl fun x => by simp [compare, diag_apply, lift_apply']

@[simp] theorem src_compare : (s.compare t).src = s.total := rfl
@[simp] theorem tgt_compare : (s.compare t).tgt = t.total := rfl
@[simp] theorem compare_self : s.compare s = s.total.id := s.diag_id

theorem compare_on : s.compare t :ₒ s.total ⟶ t.total := ⟨rfl,rfl⟩

theorem compare_inc (h : s.part = t.part) (i : ι) :
    s.compare t ⊚ s.inc i = t.inc i := by
  rw [compare_eq_desc, desc_inc]
  simpa only [h] using t.inc_on

theorem pr_compare (h : s.part = t.part) (i : ι) :
    t.pr i ⊚ s.compare t = s.pr i := by
  rw [compare_eq_lift, pr_lift]
  simpa only [h] using s.pr_on

theorem compare_apply (x : C.El) :
    s.compare t x = t.pack fun i => s.pr i x := by simp [compare, diag_apply]

theorem compare_pack (h : s.part = t.part) (x : ι → C.El) :
    s.compare t (s.pack x) = t.pack x := by
  let := Fintype.ofFinite ι
  rw [compare_apply, pack_eq (s := t), pack_eq (s := t)]
  simp [h]

theorem diag_comp_compare (h : s.part = t.part) (f : ι → C.Arr) :
    t.diag u f ⊚ s.compare t = s.diag u f :=
  Arr.ext rfl rfl fun x => by
    rw [comp_apply, diag_apply, diag_apply]
    apply congrArg u.pack
    exact funext fun i => congrArg (f i).run (congr_apply (s.pr_compare t h i) x)

theorem compare_comp_diag (h : t.part = u.part) (f : ι → C.Arr) :
    t.compare u ⊚ s.diag t f = s.diag u f :=
  Arr.ext rfl rfl fun x => by rw [comp_apply, diag_apply, compare_pack t u h, diag_apply]

theorem compare_comp_compare (h : s.part = t.part) :
    t.compare u ⊚ s.compare t = s.compare u := by
  unfold compare
  rw [← h]
  exact s.diag_comp_compare t u h _

theorem ext_inc (hp : s.part = t.part) (ht : s.total = t.total)
    (hi : s.inc = t.inc) : s = t := by
  refine Stack.ext hp ht hi (funext fun i => ?_)
  have e : s.compare t = t.total.id := by
    rw [compare_eq_desc, ← ht, ← hi, desc_inc_id]
  rw [← s.pr_compare t hp i, e, comp_id (t.src_pr i)]

theorem ext_pr (hp : s.part = t.part) (ht : s.total = t.total)
    (hp' : s.pr = t.pr) : s = t := by
  refine s.ext_inc t hp ht (funext fun i => ?_)
  have e : s.compare t = s.total.id := by
    rw [compare_eq_lift, ht, hp', lift_pr]
  rw [← s.compare_inc t hp i, e, id_comp (s.tgt_inc i)]

/-! Reindexing -/

variable [Finite κ] (e : κ ≃ ι)

@[simp] theorem reindex_total : (s.reindex e).total = s.total := rfl
@[simp] theorem reindex_part : (s.reindex e).part = fun i => s.part (e i) := rfl
@[simp] theorem reindex_inc : (s.reindex e).inc = fun i => s.inc (e i) := rfl
@[simp] theorem reindex_pr : (s.reindex e).pr = fun i => s.pr (e i) := rfl

@[simp] theorem reindex_refl : s.reindex (Equiv.refl ι) = s := rfl

theorem reindex_reindex {α : Type*} [Finite α] (d : α ≃ κ) :
    (s.reindex e).reindex d = s.reindex (d.trans e) := rfl

theorem reindex_pack (x : ι → C.El) :
    (s.reindex e).pack (fun i => x (e i)) = s.pack x := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [pack_eq, pack_eq]
  exact e.sum_comp (fun i => s.inc i (x i))

theorem reindex_lift (X : C.Ob) (f : ι → C.Arr) :
    (s.reindex e).lift X (fun i => f (e i)) = s.lift X f :=
  sumAll_reindex _ _ e fun i => s.inc i ⊚ f i

theorem reindex_desc (Y : C.Ob) (f : ι → C.Arr) :
    (s.reindex e).desc Y (fun i => f (e i)) = s.desc Y f :=
  sumAll_reindex _ _ e fun i => f i ⊚ s.pr i

theorem reindex_diag (f : ι → C.Arr) :
    (s.reindex e).diag (t.reindex e) (fun i => f (e i)) = s.diag t f :=
  sumAll_reindex _ _ e fun i => t.inc i ⊚ f i ⊚ s.pr i

@[simp] theorem reindex_compare :
    (s.reindex e).compare (t.reindex e) = s.compare t :=
  s.reindex_diag t e (fun i => (s.part i).id)

end Stack
end OAI.NumberTheory.BSD.RADCOM.Sheet
