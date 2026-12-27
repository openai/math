module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesCell
public import Mathlib.Data.Finset.Powerset

/-!
# Cubes and simplices

The default cube and simplex conventions here match the sign `#greater` used in P4.
For slots there is also a version with signs `#less`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

variable {I : Type*} [LinearOrder I]

namespace Cube

/-- The sign for inserting i in s (normalized on shrinking squares). -/
def sign (i : I) (s : Finset I) : ℤ := (-1) ^ (s.filter (i < ·)).card

open Classical in
def inc (s t : Finset I) : ℤ :=
  if h : ∃ i, i ∉ s ∧ insert i s = t then sign h.choose s else 0

lemma inc_insert (s : Finset I) (i : I) (hi : i ∉ s) :
    inc s (insert i s) = sign i s := by
  unfold inc
  split
  next h =>
    have : i ∈ insert h.choose s := h.choose_spec.2.symm ▸ Finset.mem_insert_self _ _
    rw [← (Finset.mem_insert.mp this).resolve_right hi]
  next h => exact (h ⟨i, hi, rfl⟩).elim

@[simp] lemma sign_ne_zero (i : I) (s : Finset I) : sign i s ≠ 0 :=
  pow_ne_zero _ (by decide)

lemma inc_ne_zero {s t : Finset I} : inc s t ≠ 0 ↔ ∃ i, i ∉ s ∧ insert i s = t := by
  unfold inc
  split <;> simp [*]

lemma inc_le {s t : Finset I} (h : inc s t ≠ 0) : s ≤ t := by
  obtain ⟨i, _, rfl⟩ := inc_ne_zero.mp h
  exact Finset.subset_insert _ _

lemma sign_insert (s : Finset I) (i j : I) (hj : j ∉ s) :
    sign i (insert j s) = if i < j then -sign i s else sign i s := by
  simp only [sign, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ, mul_neg_one]
  · rfl

lemma sign_anticomm (s : Finset I) (i j : I) (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j) :
    sign i s * sign j (insert i s) = -(sign j s * sign i (insert j s)) := by
  rw [sign_insert _ _ _ hi, sign_insert _ _ _ hj]
  rcases lt_or_gt_of_ne hne with h|h
  · simp [h, not_lt_of_ge h.le, mul_comm]
  · simp [h, not_lt_of_ge h.le, mul_comm]

lemma sq (s t : Finset I) : ∑ᶠ u, inc s u * inc u t = 0 := by
  by_cases h : ∀ u, inc s u * inc u t = 0
  · simp [h]
  obtain ⟨u, hu⟩ := not_forall.mp h
  obtain ⟨i, hi, rfl⟩ := inc_ne_zero.mp (left_ne_zero_of_mul hu)
  obtain ⟨j, hj', hjt⟩ := inc_ne_zero.mp (right_ne_zero_of_mul hu)
  have hj : j ∉ s := fun h => hj' (Finset.mem_insert_of_mem h)
  have hne : i ≠ j := fun h => hj' (Finset.mem_insert.mpr (.inl h.symm))
  have hi' : i ∉ insert j s := by simp [hne, hi]
  have hne' : insert i s ≠ insert j s :=
    fun e => hi' (Finset.ext_iff.mp e i |>.mp (Finset.mem_insert_self _ _))
  rw [finsum_eq_sum_of_support_subset (s := {insert i s, insert j s}) _ ?_]
  · rw [Finset.sum_pair hne', ← hjt,
        inc_insert _ _ hi, inc_insert _ _ hj', Finset.insert_comm,
        inc_insert _ _ hj, inc_insert _ _ hi', sign_anticomm s i j hi hj hne, neg_add_cancel]
  intro v hv
  change inc s v * inc v t ≠ 0 at hv
  obtain ⟨k, hk, rfl⟩ := inc_ne_zero.mp (left_ne_zero_of_mul hv)
  have hkt : k ∈ t := inc_le (right_ne_zero_of_mul hv) (Finset.mem_insert_self _ _)
  simp [← hjt, hk] at hkt
  rcases hkt with rfl|rfl <;> simp

end Cube

/-- The face differential, degree = cardinality. Signs count **greater** vertices. -/
def cube (I : Type*) [LinearOrder I] : Cell (Finset I) where
  deg s := s.card
  inc := Cube.inc
  le := Cube.inc_le
  step h := by
    obtain ⟨i, hi, rfl⟩ := Cube.inc_ne_zero.mp h
    simp [Finset.card_insert_of_notMem hi]
  finite t := t.powerset.finite_toSet.subset fun _ h => Finset.mem_powerset.mpr (Cube.inc_le h)
  sq := Cube.sq

@[simp] lemma cube_deg (s : Finset I) : (cube I).deg s = s.card := rfl
lemma cube_inc (s t : Finset I) : (cube I).inc s t = Cube.inc s t := rfl
lemma cube_inc_insert {s : Finset I} {i} (hi : i ∉ s) :
    (cube I).inc s (insert i s) = (-1) ^ (s.filter (i < ·)).card := Cube.inc_insert s i hi
lemma cube_inc_ne_zero (s t : Finset I) :
    (cube I).inc s t ≠ 0 ↔ ∃ i, i ∉ s ∧ insert i s = t := Cube.inc_ne_zero

/-- Variant counting **lesser** vertices, for slot signs. -/
def cubeLess (I : Type*) [LinearOrder I] : Cell (Finset I) :=
  @cube I (inferInstanceAs (LinearOrder Iᵒᵈ))

@[simp] lemma cubeLess_deg (s : Finset I) : (cubeLess I).deg s = s.card := rfl
lemma cubeLess_inc_insert {s : Finset I} {i} (hi : i ∉ s) :
    (cubeLess I).inc s (insert i s) = (-1) ^ (s.filter (· < i)).card := cube_inc_insert (I := Iᵒᵈ) hi

lemma cubeLess_inc_ne_zero (s t : Finset I) :
    (cubeLess I).inc s t ≠ 0 ↔ ∃ i, i ∉ s ∧ insert i s = t := cube_inc_ne_zero (I := Iᵒᵈ) _ _

/-- Faces in a finite simplex; nonempty including the maximal face. -/
abbrev Faces {α : Type*} (s : Finset α) := {t : Finset α // t ⊆ s ∧ t.Nonempty}

instance {α : Type*} (s : Finset α) : Finite (Faces s) :=
  (s.powerset.finite_toSet.subset (t := {t | t ⊆ s ∧ t.Nonempty})
    fun _ h => Finset.mem_powerset.mpr h.1).to_subtype

/-- Face differential with vertices in degree 1, signs count greater vertices. -/
def simplex (s : Finset I) : Cell (Faces s) :=
  (cube I).restrict {t | t ⊆ s ∧ t.Nonempty} ⟨fun _ hlo _ hhi _ h =>
    ⟨le_trans h.2 hhi.1, hlo.2.mono h.1⟩⟩

@[simp] lemma simplex_deg (s : Finset I) (t : Faces s) : (simplex s).deg t = t.val.card := rfl
lemma simplex_inc (s : Finset I) (t u : Faces s) :
    (simplex s).inc t u = (cube I).inc t.val u.val := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
