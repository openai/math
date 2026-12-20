module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackGrade
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-!
# Sector masks in a stack
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*}

section
variable [Finite ι] (s : C.Stack ι)

theorem mask_le_full (A : Set ι) : s.mask A ≤ s.total.full := s.box_le_full _

theorem mask_mono : Monotone s.mask := by
  intro A B h
  refine s.box_mono fun i => ?_
  by_cases hi : i ∈ A
  · simp [hi, h hi]
  · simp [hi]

@[simp] theorem mask_empty : s.mask ∅ = ⊥ := by simp [mask]

@[simp] theorem mask_univ : s.mask Set.univ = s.total.full := by simp [mask]

theorem mask_inter (A B : Set ι) : s.mask (A ∩ B) = s.mask A ⊓ s.mask B := by
  rw [mask, mask, mask, ← box_inf]
  apply congrArg
  funext i
  by_cases i ∈ A <;> by_cases i ∈ B <;> simp [*]

theorem mask_union (A B : Set ι) : s.mask (A ∪ B) = s.mask A ⊔ s.mask B := by
  rw [mask, mask, mask, ← box_sup]
  apply congrArg
  funext i
  by_cases i ∈ A <;> by_cases i ∈ B <;> simp [*]

theorem map_pr_mask (A : Set ι) (i : ι) [Decidable (i ∈ A)] :
    (s.pr i).map (s.mask A) = if i ∈ A then (s.part i).full else ⊥ := by
  rw [mask, map_pr_box']
  by_cases i ∈ A <;> simp [*]

theorem mask_le_iff {A : Set ι} {U : C.Cut} :
    s.mask A ≤ U ↔ ∀ i ∈ A, (s.inc i).im ≤ U := by
  rw [mask, box_le_iff]
  refine forall_congr' fun i => ?_
  by_cases i ∈ A <;> simp [*]

theorem mask_singleton (i : ι) : s.mask {i} = (s.inc i).im :=
  eq_of_forall_ge_iff fun _ => by simp [mask_le_iff]

theorem mem_mask {A : Set ι} {x : C.El} :
    x ∈ s.mask A ↔ x ∈ s.total.full ∧ ∀ i, i ∉ A → s.pr i x = 0 := by
  rw [mask, mem_box]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  by_cases i ∈ A <;> simp [*, pr_mem]

theorem le_mask_iff {A : Set ι} {U : C.Cut} (h : U ≤ s.total.full) :
    U ≤ s.mask A ↔ ∀ i, i ∉ A → (s.pr i).map U = ⊥ := by
  rw [mask, le_box_iff s h]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi]
    exact iff_of_true (by simpa only [tgt_pr] using (s.pr i).map_le_full U)
      (fun h => (h hi).elim)
  · simp [hi]

theorem mask_reindex {κ : Type*} [Finite κ] (e : κ ≃ ι) (A : Set ι) :
    (s.reindex e).mask (e ⁻¹' A) = s.mask A := by
  rw [mask, mask, ← s.reindex_box e]
  apply congrArg
  funext i
  simp

end

variable [Fintype ι] (s : C.Stack ι)

theorem len_mask [C.Length] (A : Set ι) [DecidablePred (· ∈ A)] :
    len (s.mask A) = ∑ i, if i ∈ A then (s.part i).rk else 0 := by
  rw [mask, len_box]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases i ∈ A <;> simp [*]
  · intro i
    by_cases i ∈ A <;> simp [*]

theorem mask_eq_sup (A : Set ι) [DecidablePred (· ∈ A)] :
    s.mask A = (Finset.univ.filter (· ∈ A)).sup fun i => (s.inc i).im :=
  eq_of_forall_ge_iff fun _ => by simp [mask_le_iff]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
