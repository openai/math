module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Slot
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Net of directions for modifications. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}

/-- A period and cuts to use as its z-durations. -/
structure Net (I T : Type) [Zero T] [LE T] where
  P : Period
  c : I → Cut T

namespace Net

variable (N : Net I T)
variable {k l : I → ℕ} {A B : Finset I} {i : I}

/-- Clearance cost on a subset of axes. -/
def subcost (A : Finset I) (k : I → ℕ) : Cut T := ∑ i ∈ A, k i • N.c i

@[simp] theorem subcost_empty (k) : N.subcost ∅ k = 0 := by simp [subcost]
@[simp] theorem subcost_singleton (i k) : N.subcost {i} k = k i • N.c i := by simp [subcost]

theorem subcost_insert [DecidableEq I] (hi : i ∉ A) (k) :
    N.subcost (insert i A) k = k i • N.c i + N.subcost A k :=
  Finset.sum_insert hi

@[simp] theorem subcost_zero (A) : N.subcost A 0 = 0 := by simp [subcost]

theorem subcost_add (A k l) : N.subcost A (k + l) = N.subcost A k + N.subcost A l := by
  simp [subcost, add_nsmul, Finset.sum_add_distrib]

theorem subcost_eq (h : ∀ i ∈ A, k i = l i) : N.subcost A k = N.subcost A l :=
  Finset.sum_congr rfl fun i hi => by rw [h i hi]

theorem subcost_mono (h : ∀ i ∈ A, k i ≤ l i) : N.subcost A k ≤ N.subcost A l :=
  Finset.sum_le_sum fun i hi => nsmul_le_nsmul_left zero_le (h i hi)

theorem subcost_subset (h : A ⊆ B) (k) : N.subcost A k ≤ N.subcost B k :=
  Finset.sum_le_sum_of_subset h

section

variable [Finite I]

/-- Twist cost of a clearance vector. -/
def cost : (I → ℕ) → Cut T :=
  letI := Fintype.ofFinite I
  N.subcost Finset.univ

theorem cost_eq [Fintype I] (k) : N.cost k = N.subcost Finset.univ k := by
  unfold cost
  rw [Subsingleton.elim (Fintype.ofFinite I) (inferInstance : Fintype I)]

@[simp] theorem cost_zero : N.cost 0 = 0 := subcost_zero ..

theorem cost_add (k l) : N.cost (k + l) = N.cost k + N.cost l := subcost_add ..

theorem cost_mono (h : k ≤ l) : N.cost k ≤ N.cost l := subcost_mono N fun i _ => h i

@[simp] theorem cost_single [DecidableEq I] (i : I) (n : ℕ) :
    N.cost (Pi.single i n) = n • N.c i := by
  let := Fintype.ofFinite I
  rw [cost_eq, subcost, Finset.sum_eq_single i] <;> simp [Pi.single_apply]
  exact fun _ h e => (h e).elim

theorem subcost_le_cost (A k) : N.subcost A k ≤ N.cost k := by
  let := Fintype.ofFinite I
  exact N.subcost_subset (Finset.subset_univ _) k

theorem le_cost (i k) : k i • N.c i ≤ N.cost k := by
  rw [← subcost_singleton]
  exact subcost_le_cost ..

/-- Cost on spectator axes, i.e. outside A. -/
def off (A : Finset I) (k : I → ℕ) : Cut T := Cut.diff (N.subcost_le_cost A k)

theorem off_add_subcost (A k) : N.off A k + N.subcost A k = N.cost k := Cut.diff_add _

theorem subcost_add_off (A k) : N.subcost A k + N.off A k = N.cost k := Cut.add_diff _

theorem off_add_one (i k) : N.off {i} k + k i • N.c i = N.cost k := by
  rw [← subcost_singleton, off_add_subcost]

theorem one_add_off (i k) : k i • N.c i + N.off {i} k = N.cost k := by
  rw [add_comm, off_add_one]

theorem off_le (A k) : N.off A k ≤ N.cost k := by
  conv_rhs => rw [← N.off_add_subcost A]
  exact le_self_add

theorem off_eq [Fintype I] [DecidableEq I] (A k) : N.off A k = N.subcost Aᶜ k := by
  apply add_right_cancel (b := N.subcost A k)
  rw [off_add_subcost, cost_eq]
  exact (Finset.sum_compl_add_sum _ _).symm

@[simp] theorem off_empty (k) : N.off ∅ k = N.cost k := by
  simpa using N.off_add_subcost ∅ k

@[simp] theorem off_zero (A) : N.off A 0 = 0 := by
  simpa using N.off_add_subcost A 0

theorem off_add (A k l) : N.off A (k + l) = N.off A k + N.off A l := by
  classical
  let := Fintype.ofFinite I
  simp [off_eq, subcost_add]

theorem off_congr (h : ∀ i ∉ A, k i = l i) : N.off A k = N.off A l := by
  classical
  let := Fintype.ofFinite I
  rw [off_eq, off_eq]
  exact N.subcost_eq fun i hi => h i (Finset.mem_compl.mp hi)

theorem off_eq_zero (h : ∀ i ∉ A, k i = 0) : N.off A k = 0 :=
  (N.off_congr (l := 0) h).trans (N.off_zero A)

@[simp] theorem off_single [DecidableEq I] (i : I) (n : ℕ) :
    N.off {i} (Pi.single i n) = 0 := by
  apply off_eq_zero
  intro j hj
  simp at hj
  simp [hj]

end

/-- Box of cuts, for a subset presented by a list of axes. -/
def box (L : List I) (k : I → ℕ) : List (Cut T) :=
  L.map fun i => k i • N.c i

@[simp] theorem box_nil (k) : N.box [] k = [] := rfl

@[simp] theorem box_cons (i L k) : N.box (i :: L) k = (k i • N.c i) :: N.box L k := rfl

@[simp] theorem box_append (L L' k) : N.box (L ++ L') k = N.box L k ++ N.box L' k :=
  List.map_append

theorem mem_box {L : List I} (hi : i ∈ L) (k) : k i • N.c i ∈ N.box L k :=
  List.mem_map.mpr ⟨i, hi, rfl⟩

end Net

namespace Space

variable {N : Net I T}
variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {A : Finset I} {i : I}
variable {a : Cut T}

theorem Map.injective_shift (f : Map X Y) (hf : Injective f) (h : Injective (Y.shift a)) :
    Injective (X.shift a) := by
  intro x y e
  exact hf (h (by rw [← f.map_shift, ← f.map_shift, e]))

theorem IsSlot.injective_shift_iff {ps} {f : Map X Y} {g : Map X Z}
    (hf : IsSlot ps f) (hg : IsSlot ps g) :
    Injective (Y.shift a) ↔ Injective (Z.shift a) :=
  ⟨(hg.compare hf).injective_shift (hg.bijective_compare hf).1,
   (hf.compare hg).injective_shift (hf.bijective_compare hg).1⟩

/-- Regularity on all boxes, i.e. any cut is regular modulo
shifts of powers in a disjoint set of axes. -/
def BoxReg (N : Net I T) (X : Space C T) : Prop :=
  ∀ (i : I) (L : List I), (i :: L).Nodup → ∀ k, Injective ((X.slot (N.box L k)).shift (N.c i))

namespace BoxReg

theorem of_iso {f : Map X Y} (h : BoxReg N X) (hf : Bijective f) : BoxReg N Y :=
  fun i L hi k => ((f.inverse hf).slot _).injective_shift
    (Map.bijective_slot (f.bijective_inverse hf) _).1 (h i L hi k)

theorem one (h : BoxReg N X) (i) : Injective (X.shift (N.c i)) :=
  (X.π []).injective_shift X.bijective_π_nil.1 (h i [] (by simp) 0)

theorem pow (h : BoxReg N X) (i) (n : ℕ) : Injective (X.shift (n • N.c i)) :=
  injective_shift_nsmul (h.one i) n

theorem pair (h : BoxReg N X) {j : I} (hne : i ≠ j) (m : ℕ) :
    Injective ((X.slot [m • N.c j]).shift (N.c i)) :=
  h i [j] (by simp [hne]) (fun _ => m)

end BoxReg

theorem injective_shift_subcost (h : ∀ i ∈ A, Injective (X.shift (N.c i))) (k) :
    Injective (X.shift (N.subcost A k)) := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [Net.subcost_empty, shift_zero]; exact injective_id
  | @insert i A hi ih =>
    rw [Net.subcost_insert _ hi]
    exact injective_shift_add (injective_shift_nsmul (h i (by simp)) _)
      (ih (fun j hj => h j (by simp [hj])))

theorem injective_shift_cost [Finite I] (h : ∀ i, Injective (X.shift (N.c i))) (k) :
    Injective (X.shift (N.cost k)) :=
  injective_shift_subcost (fun i _ => h i) _

theorem injective_shift_off [Finite I] (h : ∀ i ∉ A, Injective (X.shift (N.c i))) (k) :
    Injective (X.shift (N.off A k)) := by
  classical
  let := Fintype.ofFinite I
  rw [Net.off_eq]
  exact injective_shift_subcost (fun i hi => h i (Finset.mem_compl.mp hi)) _

namespace BoxReg

theorem subcost (h : BoxReg N X) (A k) : Injective (X.shift (N.subcost A k)) :=
  injective_shift_subcost (fun i _ => h.one i) _

theorem cost [Finite I] (h : BoxReg N X) (k) : Injective (X.shift (N.cost k)) :=
  injective_shift_cost h.one _

theorem off [Finite I] (h : BoxReg N X) (A k) : Injective (X.shift (N.off A k)) :=
  injective_shift_off (fun i _ => h.one i) _

theorem pair_off [Finite I] (h : BoxReg N X) (hi : i ∈ A) (k) (n : ℕ) :
    Injective ((X.slot [n • N.c i]).shift (N.off A k)) :=
  injective_shift_off (fun _ hj => h.pair (by rintro rfl; contradiction) _) _

end BoxReg

theorem range_shift_cancel {b : Cut T} (hi : Injective ((X.slot [a]).shift b)) (x) :
    X.shift b x ∈ Set.range (X.shift a) ↔ x ∈ Set.range (X.shift a) := by
  simp only [Set.mem_range, ← π_singleton_eq_zero, (X.π [a]).map_shift]
  exact (map_eq_zero_iff _ hi)

theorem range_shift_mono {b : Cut T} (hle : a ≤ b) :
    Set.range (X.shift b) ⊆ Set.range (X.shift a) := by
  rw [← Cut.add_diff hle, shift_add]
  rintro _ ⟨_, rfl⟩
  exact ⟨_, rfl⟩

theorem range_shift_subcost {k : I → ℕ}
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Injective ((X.slot [k j • N.c j]).shift (N.c i))) (x) :
    x ∈ Set.range (X.shift (N.subcost A k)) ↔
    ∀ i ∈ A, x ∈ Set.range (X.shift (k i • N.c i)) := by
  classical
  constructor
  · intro hx i hi
    apply range_shift_mono _ hx
    rw [← N.subcost_singleton]
    exact N.subcost_subset (by simp [hi]) _
  · induction A using Finset.induction_on generalizing x with
    | empty =>
      rw [Net.subcost_empty, shift_zero]
      exact fun _ => ⟨_, rfl⟩
    | @insert i A hi ih =>
      intro hx
      obtain ⟨y, rfl⟩ := hx i (by simp)
      have : y ∈ Set.range (X.shift (N.subcost A k)) := by
        refine ih (fun i' hi' j hj => h i' (by simp [hi']) j (by simp [hj])) y ?_
        intro j hj
        have hh := h i (by simp) j (by simp [hj]) (by rintro rfl; contradiction)
        exact (range_shift_cancel (injective_shift_nsmul hh (k i)) _).mp (hx j (by simp [hj]))
      obtain ⟨z, rfl⟩ := this
      rw [Net.subcost_insert _ hi, shift_add]
      exact ⟨z, rfl⟩

theorem BoxReg.range_cost [Finite I] (h : BoxReg N X) (k) (x) :
    x ∈ Set.range (X.shift (N.cost k)) ↔
    ∀ i, x ∈ Set.range (X.shift (k i • N.c i)) := by
  let := Fintype.ofFinite I
  rw [Net.cost_eq, range_shift_subcost (fun _ _ _ _ hne => h.pair hne _)]
  simp

end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
