module
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Meets: anchored infimum

`meets x f` is `x` intersected with all of `f i`, robust when the index
is empty even without a top element.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM
open Set Function

variable {α : Type*} {ι κ : Sort*}

def meets [InfSet α] (x : α) (f : ι → α) : α := sInf (insert x (range f))

variable [ConditionallyCompleteLattice α] [OrderBot α] {x y z : α} {f g : ι → α}

theorem isGLB_meets (x : α) (f : ι → α) :
    IsGLB (insert x (range f)) (meets x f) :=
  isGLB_csInf (insert_nonempty ..)

theorem meets_le_self (x : α) (f : ι → α) : meets x f ≤ x :=
  (isGLB_meets x f).1 (mem_insert ..)

theorem meets_le (x : α) (f : ι → α) (i : ι) : meets x f ≤ f i :=
  (isGLB_meets x f).1 (Or.inr (mem_range_self ..))

theorem le_meets (h : y ≤ x) (hf : ∀ i, y ≤ f i) : y ≤ meets x f :=
  (isGLB_meets x f).2 (by rintro _ (rfl | ⟨i, rfl⟩); exact h; exact hf i)

@[simp]
theorem le_meets_iff : y ≤ meets x f ↔ y ≤ x ∧ ∀ i, y ≤ f i :=
  ⟨fun h => ⟨h.trans (meets_le_self ..), fun i => h.trans (meets_le _ _ i)⟩,
   fun h => le_meets h.1 h.2⟩

theorem meets_mono (h : x ≤ y) (hf : ∀ i, f i ≤ g i) : meets x f ≤ meets y g :=
  le_meets ((meets_le_self x f).trans h) (fun i => (meets_le x f i).trans (hf i))

theorem meets_eq [Nonempty ι] (x : α) (f : ι → α) : meets x f = x ⊓ ⨅ i, f i :=
  eq_of_forall_le_iff (fun z => by rw [le_meets_iff, le_inf_iff, le_ciInf_iff (by bddDefault)])

@[simp] theorem meets_bot (f : ι → α) : meets ⊥ f = ⊥ :=
  eq_bot_iff.mpr (meets_le_self ..)

@[simp] theorem meets_empty [IsEmpty ι] (x : α) (f : ι → α) : meets x f = x :=
  eq_of_forall_le_iff (by simp)

@[simp] theorem meets_const [Nonempty ι] (x y : α) : meets x (fun _ : ι => y) = x ⊓ y :=
  eq_of_forall_le_iff (by simp)

theorem meets_comp_surjective (x : α) (f : ι → α) {p : κ → ι} (hp : Surjective p) :
    meets x (fun i => f (p i)) = meets x f :=
  eq_of_forall_le_iff (fun z => by
    rw [le_meets_iff, le_meets_iff]
    exact and_congr_right fun _ => (hp.forall (p := fun i => z ≤ f i)).symm)

theorem meets_inf_left (x y : α) (f : ι → α) :
    meets (x ⊓ y) f = x ⊓ meets y f :=
  eq_of_forall_le_iff (by simp [and_assoc])

theorem meets_inf_meets (x y : α) (f g : ι → α) :
    meets x f ⊓ meets y g = meets (x ⊓ y) (fun i => f i ⊓ g i) :=
  eq_of_forall_le_iff (by simp [forall_and, and_assoc, and_left_comm])

theorem meets_inf (x : α) (f g : ι → α) :
    meets x (fun i => f i ⊓ g i) = meets x f ⊓ meets x g := by
  rw [meets_inf_meets, inf_idem]

theorem meets_clip (x : α) (f : ι → α) :
    meets x (fun i => x ⊓ f i) = meets x f :=
  eq_of_forall_le_iff fun z => by
    rw [le_meets_iff, le_meets_iff]
    exact and_congr_right fun h => by simp [h]

theorem meets_comm (x : α) (f : ι → α) (g : κ → α) :
    meets (meets x f) g = meets (meets x g) f :=
  eq_of_forall_le_iff (by simp [and_assoc, and_comm, and_left_comm])

theorem meets_sum {I J : Type*} (x : α) (f : I ⊕ J → α) :
    meets x f = meets (meets x (fun i => f (.inl i))) (fun j => f (.inr j)) :=
  eq_of_forall_le_iff (by simp [and_assoc])

theorem meets_option {I : Type*} (x : α) (f : Option I → α) :
    meets x f = meets (x ⊓ f none) (fun i => f (some i)) :=
  eq_of_forall_le_iff (by simp [and_assoc, Option.forall])

end OAI.NumberTheory.BSD.RADCOM
