module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistGeometry
import Mathlib.Tactic.Abel

/-!
# Passive axes of twists

Basic API for base, live axes and boxplus. A (possibly infinite)
ambient set A of axes is used with reference pole r on the
passive axes.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist

variable {A P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]

@[simp] lemma base_pole (r : P) (a : A) : (base r : Twist A P S).pole a = r := rfl
@[simp] lemma base_seam (r : P) : (base r : Twist A P S).seam = 0 := rfl

variable [AddCommGroup P] (r : P)

@[simp] lemma base_zero : (base 0 : Twist A P S) = 0 := rfl

lemma notMem_live (D : Twist A P S) (a : A) :
    a ∉ D.live r ↔ D.pole a = r ∧ ∀ b, D.seam a b = 0 := by
  change (¬(D.pole a - r ≠ 0 ∨ ∃ b, D.seam a b - 0 ≠ 0)) ↔ _
  simp [sub_eq_zero]

@[simp] lemma live_base : (base r : Twist A P S).live r = ∅ :=
  Set.eq_empty_of_forall_notMem (fun _ => (notMem_live ..).2 ⟨rfl, fun _ => rfl⟩)

variable {r} {D E : Twist A P S} {a b : A}

lemma pole_of_notMem_live (h : a ∉ D.live r) : D.pole a = r :=
  ((notMem_live ..).1 h).1

lemma seam_of_notMem_live (h : a ∉ D.live r) (b : A) : D.seam a b = 0 :=
  ((notMem_live ..).1 h).2 b

lemma seam_of_notMem_live' (h : b ∉ D.live r) (a : A) : D.seam a b = 0 := by
  rw [← D.seam.symm b a, seam_of_notMem_live h a, map_zero]

lemma eq_base_of_live_eq_empty (h : D.live r = ∅) : D = base r := by
  have hh (a : A) : a ∉ D.live r := h.symm ▸ Set.notMem_empty _
  exact Twist.ext (funext fun a => pole_of_notMem_live (hh a))
    (SeamTuple.ext (funext fun a => funext (seam_of_notMem_live (hh a))))

section

variable (r D E) (F : Twist A P S)

lemma boxplus_pole (a) : (D.boxplus r E).pole a = D.pole a + E.pole a - r := rfl

@[simp] lemma boxplus_seam : (D.boxplus r E).seam = D.seam + E.seam :=
  sub_zero _

@[simp] lemma boxplus_base : D.boxplus r (base r) = D := add_sub_cancel_right ..
@[simp] lemma base_boxplus : (base r).boxplus r D = D := add_sub_cancel_left ..

lemma boxplus_comm : D.boxplus r E = E.boxplus r D :=
  congrArg (· - base r) (add_comm D E)

lemma boxplus_assoc : (D.boxplus r E).boxplus r F = D.boxplus r (E.boxplus r F) := by
  unfold boxplus
  abel

end

lemma boxplus_le_boxplus [PartialOrder P] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
    (r : P) {D' E'} (h : D ≤ D') (h' : E ≤ E') :
    D.boxplus r E ≤ D'.boxplus r E' :=
  sub_le_sub_right (add_le_add h h') _

lemma boxplus_pole_of_notMem_right (h : a ∉ E.live r) :
    (D.boxplus r E).pole a = D.pole a := by
  rw [boxplus_pole, pole_of_notMem_live h, add_sub_cancel_right]

lemma boxplus_pole_of_notMem_left (h : a ∉ D.live r) :
    (D.boxplus r E).pole a = E.pole a := by
  rw [boxplus_comm, boxplus_pole_of_notMem_right h]

lemma boxplus_seam_of_notMem_right (h : a ∉ E.live r) (b : A) :
    (D.boxplus r E).seam a b = D.seam a b := by
  rw [boxplus_seam]
  change D.seam a b + E.seam a b = _
  rw [seam_of_notMem_live h, add_zero]

lemma boxplus_seam_of_notMem_left (h : a ∉ D.live r) (b : A) :
    (D.boxplus r E).seam a b = E.seam a b := by
  rw [boxplus_comm, boxplus_seam_of_notMem_right h]

lemma mem_live_boxplus_iff (h : a ∉ E.live r) :
    a ∈ (D.boxplus r E).live r ↔ a ∈ D.live r := by
  rw [← not_iff_not]
  simp only [notMem_live, boxplus_pole_of_notMem_right h, boxplus_seam_of_notMem_right h]

lemma live_boxplus_subset (r : P) (D E : Twist A P S) :
    (D.boxplus r E).live r ⊆ D.live r ∪ E.live r := by
  intro a ha
  by_cases h : a ∈ E.live r
  · exact Or.inr h
  · exact Or.inl ((mem_live_boxplus_iff h).mp ha)

lemma live_boxplus (hd : Disjoint (D.live r) (E.live r)) :
    (D.boxplus r E).live r = D.live r ∪ E.live r := by
  apply (live_boxplus_subset ..).antisymm
  rintro a (ha|ha)
  · exact (mem_live_boxplus_iff (Set.disjoint_left.mp hd ha)).mpr ha
  · rw [boxplus_comm]
    exact (mem_live_boxplus_iff (Set.disjoint_right.mp hd ha)).mpr ha

lemma disjoint_live_boxplus {s : Set A}
    (h : Disjoint s (D.live r)) (k : Disjoint s (E.live r)) :
    Disjoint s ((D.boxplus r E).live r) :=
  (disjoint_sup_right.mpr ⟨h, k⟩).mono_right (live_boxplus_subset ..)

section

variable [Nulls S]

omit [AddCommGroup P] in
lemma null_base (r : P) : (base r : Twist A P S).Null :=
  fun _ _ => (nulls S).zero_mem

lemma Null.boxplus (h : D.Null) (k : E.Null) : (D.boxplus r E).Null := by
  intro a b
  rw [boxplus_seam]
  exact (nulls S).add_mem (h a b) (k a b)

end

variable {W : Type*} [AddCommGroup W] [PartialOrder W] [PartialOrder P] [Mass P W] [Mass S W]

lemma width_of_notMem_live (h : a ∉ D.live r) : D.width a = mass r := by
  simp [width, SeamTuple.offset, pole_of_notMem_live h, seam_of_notMem_live h]

@[simp] lemma width_base (r : P) (a : A) : (base r : Twist A P S).width a = mass r :=
  width_of_notMem_live (by simp)

lemma boxplus_width_of_notMem_right (h : a ∉ E.live r) :
    (D.boxplus r E).width a = D.width a := by
  simp only [width, SeamTuple.offset,
    boxplus_pole_of_notMem_right h, boxplus_seam_of_notMem_right h]

lemma boxplus_width_of_notMem_left (h : a ∉ D.live r) :
    (D.boxplus r E).width a = E.width a := by
  rw [boxplus_comm, boxplus_width_of_notMem_right h]

lemma boxplus_width_nonneg (h : ∀ i, 0 ≤ D.width i) (k : ∀ i, 0 ≤ E.width i)
    (hd : Disjoint (D.live r) (E.live r)) (i : A) : 0 ≤ (D.boxplus r E).width i := by
  by_cases hi : i ∈ E.live r
  · rw [boxplus_width_of_notMem_left (Set.disjoint_right.mp hd hi)]
    exact k i
  · rw [boxplus_width_of_notMem_right hi]
    exact h i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist
