module

public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite partitions of unity by orthogonal idempotents

Used in FullSha to work with decompositions at the level of endomorphism
rings. Same condition as mathlib's `CompleteOrthogonalIdempotents`,
bundling it with the family.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

structure Blocks (ι R : Type*) [Fintype ι] [Semiring R] where
  p : ι → R
  pp (i) : p i * p i = p i
  ortho {i j} : i ≠ j → p i * p j = 0
  sum : ∑ i, p i = 1

namespace Blocks

variable {ι R : Type*} [Fintype ι] [Semiring R] (b : Blocks ι R)
variable {S : Type*} [Semiring S]

attribute [simp] pp sum

@[ext] theorem ext {b c : Blocks ι R} (h : ∀ i, b.p i = c.p i) : b = c := by
  cases b; cases c; congr; exact funext h


theorem p_mul_p [DecidableEq ι] (i j) :
    b.p i * b.p j = if i = j then b.p i else 0 := by
  split
  · subst j; exact b.pp _
  · exact b.ortho ‹_›

theorem commute (i j) : Commute (b.p i) (b.p j) := by
  by_cases h : i = j
  · exact h ▸ Commute.refl _
  rw [commute_iff_eq, b.ortho h, b.ortho (Ne.symm h)]

theorem mul_p_ext {f g} (h : ∀ i, f * b.p i = g * b.p i) : f = g := by
  rw [← mul_one f, ← mul_one g, ← b.sum, Finset.mul_sum, Finset.mul_sum]
  simp_rw [h]

theorem p_mul_ext {f g} (h : ∀ i, b.p i * f = b.p i * g) : f = g := by
  rw [← one_mul f, ← one_mul g, ← b.sum, Finset.sum_mul, Finset.sum_mul]
  simp_rw [h]

def map (f : R →+* S) : Blocks ι S where
  p i := f (b.p i)
  pp i := by rw [← map_mul, pp]
  ortho h := by rw [← map_mul, b.ortho h, map_zero]
  sum := by rw [← map_sum, sum, map_one]

@[simp] theorem map_p (f : R →+* S) (i) : (b.map f).p i = f (b.p i) := rfl

/-- Right control, no commutation required to define. -/
def control (f : ι → R) : R := ∑ i, f i * b.p i

theorem control_def (f : ι → R) : b.control f = ∑ i, f i * b.p i := rfl

@[simp] theorem control_const (x : R) : b.control (fun _ ↦ x) = x := by
  rw [control, ← Finset.mul_sum, sum, mul_one]

theorem control_def' {f} (h : ∀ i, Commute (f i) (b.p i)) :
    b.control f = ∑ i, b.p i * f i :=
  Finset.sum_congr rfl fun i _ ↦ h i

@[simp] theorem control_p (f : ι → R) (i) : b.control f * b.p i = f i * b.p i := by
  rw [control, Finset.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [mul_assoc, pp]
  · intro j _ h; rw [mul_assoc, b.ortho h, mul_zero]

theorem p_control {f} (h : ∀ i, Commute (f i) (b.p i)) (i) :
    b.p i * b.control f = b.p i * f i := by
  rw [control_def' _ h, Finset.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [← mul_assoc, pp]
  · intro j _ h; rw [← mul_assoc, b.ortho (Ne.symm h), zero_mul]

theorem commute_control_p {f} (h : ∀ i, Commute (f i) (b.p i)) (i) :
    Commute (b.control f) (b.p i) := by
  rw [commute_iff_eq, control_p, b.p_control h]
  exact h i

theorem mul_control (x : R) (f) :
    x * b.control f = b.control (fun i ↦ x * f i) := by
  simp [control, Finset.mul_sum, mul_assoc]

theorem control_mul (f) {x} (h : ∀ i, Commute x (b.p i)) :
    b.control f * x = b.control (fun i ↦ f i * x) := by
  simp_rw [control, Finset.sum_mul, mul_assoc, fun i ↦ (h i).eq]

theorem control_mul_control (f) {g} (h : ∀ i, Commute (g i) (b.p i)) :
    b.control f * b.control g = b.control (fun i ↦ f i * g i) := by
  apply b.mul_p_ext
  intro i
  rw [mul_assoc, control_p, control_p, mul_assoc, (h i).eq, ← mul_assoc, control_p, mul_assoc]

theorem control_add (f g) :
    b.control f + b.control g = b.control (fun i ↦ f i + g i) := by
  simp [control, add_mul, Finset.sum_add_distrib]

theorem commute_control {f x} (h : ∀ i, Commute x (b.p i))
    (h' : ∀ i, Commute x (f i)) : Commute x (b.control f) :=
  Commute.sum_right _ _ _ (fun i _ ↦ (h' i).mul_right (h i))

theorem map_control (φ : R →+* S) (f) :
    φ (b.control f) = (b.map φ).control (fun i ↦ φ (f i)) := by
  simp [control]

section
variable (f : ι → Rˣ) (h : ∀ i, Commute (f i : R) (b.p i))
include h

/-- Control by diagonal automorphisms. -/
def unit : Rˣ where
  val := b.control (fun i ↦ f i)
  inv := b.control (fun i ↦ ↑(f i)⁻¹)
  val_inv := by rw [b.control_mul_control _ (fun i ↦ (h i).units_inv_left)]; simp
  inv_val := by rw [b.control_mul_control _ h]; simp

@[simp] theorem val_unit : (b.unit f h : R) = b.control (fun i ↦ f i) := rfl
@[simp] theorem val_inv_unit :
    (↑(b.unit f h)⁻¹ : R) = b.control (fun i ↦ ↑(f i)⁻¹) := rfl

end

open Classical in
/-- Select an arbitrary set of blocks. -/
def sel (s : Set ι) : R := ∑ i ∈ s.toFinset, b.p i

theorem sel_def (s : Set ι) [Fintype s] :
    b.sel s = ∑ i ∈ s.toFinset, b.p i := by
  classical
  unfold sel
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext; simp

@[simp] theorem sel_finset (s : Finset ι) :
    b.sel s = ∑ i ∈ s, b.p i := by
  classical
  unfold sel
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext; simp

@[simp] theorem sel_univ : b.sel Set.univ = 1 := by classical simp [sel]
@[simp] theorem sel_empty : b.sel ∅ = 0 := by classical simp [sel]
@[simp] theorem sel_singleton (i) : b.sel {i} = b.p i := by classical simp [sel]

theorem commute_sel {x} (h : ∀ i, Commute x (b.p i)) (s) :
    Commute x (b.sel s) :=
  Commute.sum_right _ _ _ fun i _ ↦ h i

theorem commute_p_sel (i s) : Commute (b.p i) (b.sel s) :=
  b.commute_sel (b.commute i) s

theorem commute_sel_sel (s t) : Commute (b.sel s) (b.sel t) :=
  b.commute_sel (fun i ↦ (b.commute_p_sel i s).symm) t

theorem sel_p_of_mem {s : Set ι} {i} (h : i ∈ s) : b.sel s * b.p i = b.p i := by
  rw [sel, Finset.sum_mul, Finset.sum_eq_single_of_mem i (by simpa using h), pp]
  exact fun j _ ↦ b.ortho

theorem sel_p_of_notMem {s : Set ι} {i} (h : i ∉ s) : b.sel s * b.p i = 0 := by
  rw [sel, Finset.sum_mul]
  exact Finset.sum_eq_zero fun j hj ↦ b.ortho (ne_of_mem_of_not_mem (by simpa using hj) h)

theorem p_sel_of_mem {s : Set ι} {i} (h : i ∈ s) : b.p i * b.sel s = b.p i := by
  rw [(b.commute_p_sel ..).eq, b.sel_p_of_mem h]

theorem p_sel_of_notMem {s : Set ι} {i} (h : i ∉ s) : b.p i * b.sel s = 0 := by
  rw [(b.commute_p_sel ..).eq, b.sel_p_of_notMem h]

theorem sel_p (s : Set ι) (i) [Decidable (i ∈ s)] :
    b.sel s * b.p i = if i ∈ s then b.p i else 0 := by
  split
  · exact b.sel_p_of_mem ‹_›
  · exact b.sel_p_of_notMem ‹_›

theorem p_sel (i) (s : Set ι) [Decidable (i ∈ s)] :
    b.p i * b.sel s = if i ∈ s then b.p i else 0 :=
  (b.commute_p_sel ..).eq.trans (b.sel_p ..)

theorem sel_mul_sel (s t) : b.sel s * b.sel t = b.sel (s ∩ t) := by
  classical
  apply b.mul_p_ext; intro i
  rw [mul_assoc, sel_p, sel_p]
  by_cases h : i ∈ t
  · simp [h, sel_p]
  · simp [h]

@[simp] theorem sel_mul_self (s) : b.sel s * b.sel s = b.sel s := by
  rw [sel_mul_sel, Set.inter_self]

theorem sel_mul_sel_of_disjoint {s t} (h : Disjoint s t) : b.sel s * b.sel t = 0 := by
  rw [sel_mul_sel, Set.disjoint_iff_inter_eq_empty.mp h, sel_empty]

theorem sel_union {s t} (h : Disjoint s t) :
    b.sel (s ∪ t) = b.sel s + b.sel t := by
  classical
  apply b.mul_p_ext; intro i
  rw [sel_p, add_mul, sel_p, sel_p]
  by_cases hi : i ∈ s
  · simp [hi, Set.disjoint_left.mp h hi]
  · simp [hi]

@[simp] theorem sel_add_sel_compl (s) : b.sel s + b.sel sᶜ = 1 := by
  rw [← b.sel_union disjoint_compl_right, Set.union_compl_self, sel_univ]

@[simp] theorem map_sel (f : R →+* S) (s) :
    (b.map f).sel s = f (b.sel s) := by simp [sel]

theorem control_sel (f) (s : Set ι) [Fintype s] :
    b.control f * b.sel s = ∑ i ∈ s.toFinset, f i * b.p i := by
  simp [sel_def, Finset.mul_sum]

theorem commute_control_sel {f} (h : ∀ i, Commute (f i) (b.p i)) (s) :
    Commute (b.control f) (b.sel s) :=
  b.commute_sel (b.commute_control_p h) s

variable {κ : Type*} [Fintype κ]

def merge (q : ι → κ) : Blocks κ R where
  p j := b.sel (q ⁻¹' {j})
  pp _ := b.sel_mul_self _
  ortho h := b.sel_mul_sel_of_disjoint ((Set.disjoint_singleton.mpr h).preimage _)
  sum := by
    classical
    apply b.mul_p_ext
    intro i
    simp [Finset.sum_mul, sel_p]

@[simp] theorem merge_p (q : ι → κ) (j) :
    (b.merge q).p j = b.sel (q ⁻¹' {j}) := rfl

@[simp] theorem merge_sel (q : ι → κ) (s) :
    (b.merge q).sel s = b.sel (q ⁻¹' s) := by
  classical
  apply b.mul_p_ext
  intro i
  rw [sel_def, Finset.sum_mul]
  simp [sel_p]

theorem merge_control (q : ι → κ) (f) :
    (b.merge q).control f = b.control (fun i ↦ f (q i)) := by
  classical
  apply b.mul_p_ext
  intro i
  rw [control_p, control, Finset.sum_mul]
  simp [mul_assoc, sel_p, mul_ite]

theorem sel_preimage (q : ι → κ) (s : Set κ) [Fintype s] :
    b.sel (q ⁻¹' s) = ∑ j ∈ s.toFinset, b.sel (q ⁻¹' {j}) := by
  rw [← merge_sel, sel_def]
  simp only [merge_p]

theorem sum_sel (q : ι → κ) : ∑ j, b.sel (q ⁻¹' {j}) = 1 :=
  (b.merge q).sum

end Blocks
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
