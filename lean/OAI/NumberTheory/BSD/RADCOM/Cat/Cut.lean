module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Basic
public import Mathlib.Order.ModularLattice
public import Mathlib.Data.Finset.Lattice.Fold

/-! The external cut lattice. Finite fiber decomposition. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {x y z : C.El}

namespace Cut

instance : IsModularLattice C.Cut where
  sup_inf_le_assoc_of_le := by
    intro U V W h x hx
    obtain ⟨hx, hxW⟩ := mem_inf.mp hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
    refine add_mem_sup hy ⟨hz, ?_⟩
    simpa using W.sub_mem hxW (h hy)

theorem sum_mem {ι : Type*} (U : C.Cut) {s : Finset ι} {a : ι → C.El}
    (h : ∀ i ∈ s, a i ∈ U) : ∑ i ∈ s, a i ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact U.zero_mem
  | @insert i s hn ih =>
    rw [Finset.sum_insert hn]
    exact U.add_mem (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sup_inf_full_distrib (U V : C.Cut) (X : C.Ob) :
    (U ⊔ V) ⊓ X.full = (U ⊓ X.full) ⊔ (V ⊓ X.full) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx.1
    rw [← Ob.id_apply hx.2, map_add]
    exact add_mem_sup ⟨X.id_mem_of_mem hy, X.id_mem y⟩ ⟨X.id_mem_of_mem hz, X.id_mem z⟩
  · exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)

theorem finset_sup_inf_full_distrib {ι : Type*} (s : Finset ι) (U : ι → C.Cut) (X : C.Ob) :
    s.sup U ⊓ X.full = s.sup (fun i => U i ⊓ X.full) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, sup_inf_full_distrib, ih]

theorem le_of_inf_full_le (h : ∀ X : C.Ob, U ⊓ X.full ≤ V) : U ≤ V := by
  obtain ⟨s, hs⟩ := C.adm_finite U.adm
  intro x hx
  rw [← hs x hx]
  exact V.sum_mem fun X _ => h X ⟨X.id_mem_of_mem hx, X.id_mem x⟩

theorem le_iff_inf_full_le :
    U ≤ V ↔ ∀ X : C.Ob, U ⊓ X.full ≤ V ⊓ X.full :=
  ⟨fun h _ => inf_le_inf_right _ h, fun h => le_of_inf_full_le fun X => (h X).trans inf_le_left⟩

theorem eq_of_inf_full_eq (h : ∀ X : C.Ob, U ⊓ X.full = V ⊓ X.full) : U = V :=
  le_antisymm (le_iff_inf_full_le.mpr fun X => (h X).le)
    (le_iff_inf_full_le.mpr fun X => (h X).ge)

theorem exists_support (U : C.Cut) :
    ∃ s : Finset C.Ob, ∀ X, X ∈ s ↔ U ⊓ X.full ≠ ⊥ := by
  classical
  obtain ⟨s, hs⟩ := C.adm_finite U.adm
  refine ⟨s.filter fun X => U ⊓ X.full ≠ ⊥, fun X => ?_⟩
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  by_contra hn
  apply h
  apply bot_unique
  intro x hx
  rw [← hs x hx.1]
  exact mem_bot.mpr (Finset.sum_eq_zero fun Y hY =>
    Ob.id_apply_of_ne (X := Y) (Y := X) (by rintro rfl; contradiction) hx.2)

def support (U : C.Cut) : Finset C.Ob := (exists_support U).choose

theorem mem_support : X ∈ U.support ↔ U ⊓ X.full ≠ ⊥ :=
  (exists_support U).choose_spec X

theorem not_mem_support : X ∉ U.support ↔ U ⊓ X.full = ⊥ := by
  rw [mem_support, not_ne_iff]

theorem support_mono (h : U ≤ V) : U.support ⊆ V.support := by
  intro X
  rw [mem_support, mem_support]
  exact fun hu hv => hu <| bot_unique ((inf_le_inf_right _ h).trans hv.le)

@[simp] theorem support_bot : (⊥ : C.Cut).support = ∅ := by
  ext X; simp [mem_support]

@[simp] theorem support_sup [DecidableEq C.Ob] (U V : C.Cut) :
    (U ⊔ V).support = U.support ∪ V.support := by
  ext X
  rw [Finset.mem_union, mem_support, mem_support, mem_support,
      sup_inf_full_distrib, Ne, sup_eq_bot_iff, not_and_or]

theorem inf_full_ne (h : U ≤ X.full) (hne : X ≠ Y) : U ⊓ Y.full = ⊥ :=
  bot_unique ((X.full_disjoint hne) (inf_le_left.trans h) inf_le_right)

theorem support_singleton (h : U ≤ X.full) : U.support ⊆ {X} := by
  intro Y hY
  rw [Finset.mem_singleton]
  by_contra hne
  exact mem_support.mp hY (inf_full_ne h (Ne.symm hne))

theorem sup_inf_full_of_subset {s : Finset C.Ob} (h : U.support ⊆ s) :
    (s.sup fun X => U ⊓ X.full) = U := by
  apply le_antisymm
  · exact Finset.sup_le fun _ _ => inf_le_left
  · apply le_of_inf_full_le
    intro X
    by_cases hx : X ∈ U.support
    · exact Finset.le_sup (f := fun X => U ⊓ X.full) (h hx)
    · rw [not_mem_support.mp hx]; exact bot_le

theorem sup_inf_full (U : C.Cut) :
    (U.support.sup fun X => U ⊓ X.full) = U :=
  sup_inf_full_of_subset (fun _ => id)

@[elab_as_elim]
theorem induction_sup {P : C.Cut → Prop} (single : ∀ (X : C.Ob) U, U ≤ X.full → P U)
    (sup : ∀ U V, P U → P V → P (U ⊔ V)) (U : C.Cut) : P U := by
  classical
  rw [← U.sup_inf_full]
  induction U.support using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact single 0 ⊥ bot_le
  | insert X s h ih =>
    rw [Finset.sup_insert]
    exact sup _ _ (single X _ inf_le_right) ih

section

variable {L : Type*} [SemilatticeSup L] [OrderBot L]
variable (f : C.Ob → C.Cut → L)

/-- Join extension from fiber cuts; the data on `X` are only used on cuts ≤ X.full. -/
def extend (U : C.Cut) : L :=
  U.support.sup fun X => f X (U ⊓ X.full)

@[simp] theorem extend_bot : extend f ⊥ = ⊥ := by rw [extend, support_bot, Finset.sup_empty]

variable (h : ∀ X, f X ⊥ = ⊥)
include h

theorem extend_le {l : L} :
    extend f U ≤ l ↔ ∀ X, f X (U ⊓ X.full) ≤ l := by
  rw [extend, Finset.sup_le_iff]
  refine ⟨fun h' X => ?_, fun h' X _ => h' X⟩
  by_cases hx : X ∈ U.support
  · exact h' X hx
  rw [not_mem_support.mp hx, h]; exact bot_le

theorem extend_single (hu : U ≤ X.full) :
    extend f U = f X U := by
  apply le_antisymm
  · rw [extend_le f h]
    intro Y
    by_cases he : X = Y
    · subst Y; rw [inf_of_le_left hu]
    · rw [inf_full_ne hu he, h]; exact bot_le
  · simpa only [inf_of_le_left hu] using (extend_le f h (U := U)).mp le_rfl X

theorem extend_sup
    (hm : ∀ (X : C.Ob) U V, U ≤ X.full → V ≤ X.full →
      f X (U ⊔ V) = f X U ⊔ f X V)
    (U V : C.Cut) : extend f (U ⊔ V) = extend f U ⊔ extend f V := by
  apply eq_of_forall_ge_iff
  intro t
  rw [sup_le_iff, extend_le f h, extend_le f h, extend_le f h, ← forall_and]
  apply forall_congr'
  intro X
  rw [sup_inf_full_distrib, hm _ _ _ inf_le_right inf_le_right, sup_le_iff]

end
end Cut
end OAI.NumberTheory.BSD.RADCOM.Sheet
