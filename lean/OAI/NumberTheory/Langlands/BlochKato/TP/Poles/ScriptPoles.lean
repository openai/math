module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.TPPoles
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Strip, point and offset poles

A box pole `box (u,v)` budgets an interval with endpoints -v and u.
Thus its width is u+v. Two convenient special cases are intervals
starting at 0 (strips) and singleton intervals (points).
Every pole, not necessarily a box, can be written as a strip plus a
width-zero "offset". On boxes the offset is the lower endpoint as a point pole.
All of these manipulations also work with formal intervals of negative width.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Poles

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]

def strip : ℝ →ₗ[ℝ] P := box.comp (LinearMap.inl ..)

def point : ℝ →ₗ[ℝ] P :=
  box.comp (LinearMap.id.prod (-LinearMap.id))

def offset : P →ₗ[ℝ] P :=
  LinearMap.id - strip.comp width

theorem strip_eq (s : ℝ) : (strip s : P) = box (s, 0) := rfl
theorem point_eq (s : ℝ) : (point s : P) = box (s, -s) := rfl
theorem offset_eq (p : P) : offset p = p - strip (width p) := rfl

theorem strip_one : strip 1 = H P := rfl

theorem smul_H (s : ℝ) : s • H P = strip s := by
  rw [← strip_one, ← map_smul, smul_eq_mul, mul_one]

@[simp] theorem width_H : width (H P) = 1 := by simp [H]
@[simp] theorem width_J : width (J P) = 1 := by simp [J]

@[simp] theorem width_strip (s : ℝ) : width (strip s : P) = s := by simp [strip_eq]
@[simp] theorem width_point (s : ℝ) : width (point s : P) = 0 := by simp [point_eq]
@[simp] theorem width_offset (p : P) : width (offset p) = 0 := by simp [offset_eq]

@[simp] theorem offset_strip (s : ℝ) : offset (strip s : P) = 0 := by simp [offset_eq]

@[simp] theorem offset_point (s : ℝ) : offset (point s : P) = point s := by simp [offset_eq]

@[simp] theorem offset_offset (p : P) : offset (offset p) = offset p := by
  rw [offset_eq, width_offset, map_zero, sub_zero]

@[simp] theorem offset_box (t : ℝ × ℝ) : offset (box t : P) = point (-t.2) := by
  rw [offset_eq, width_box, strip_eq, point_eq, ← map_sub]
  congr 1
  ext <;> simp

@[simp] theorem offset_add_strip (p : P) : offset p + strip (width p) = p :=
  sub_add_cancel _ _

@[simp] theorem strip_add_offset (p : P) : strip (width p) + offset p = p :=
  (add_comm ..).trans (offset_add_strip p)

@[simp] theorem strip_le_strip (s t : ℝ) : (strip s : P) ≤ strip t ↔ s ≤ t := by
  rw [strip_eq, strip_eq, box_le_box]
  change s ≤ t ∧ (0 : ℝ) ≤ 0 ↔ _
  simp

theorem strip_mono : Monotone (strip (P := P)) := fun _ _ h => (strip_le_strip ..).2 h

@[simp] theorem box_nonneg (t : ℝ × ℝ) : (0 : P) ≤ box t ↔ 0 ≤ t := by
  rw [← map_zero (box (P := P)), box_le_box]

@[simp] theorem strip_nonneg (s : ℝ) : (0 : P) ≤ strip s ↔ 0 ≤ s := by
  rw [← map_zero (strip (P := P)), strip_le_strip]

@[simp] theorem H_nonneg : 0 ≤ H P := by rw [← strip_one, strip_nonneg]; exact zero_le_one

@[simp] theorem J_nonneg : 0 ≤ J P := (box_nonneg _).2 ⟨le_rfl, zero_le_one⟩

theorem cover_mono : Monotone (cover (P := P)) :=
  fun _ _ h => (cover_le ..).2 (h.trans (le_box_cover _))

@[simp] theorem cover_zero : cover (0 : P) = 0 := by
  rw [← map_zero (box (P := P)), cover_box]

@[simp] theorem cover_strip (s : ℝ) : cover (strip s : P) = (s, 0) := cover_box _
@[simp] theorem cover_point (s : ℝ) : cover (point s : P) = (s, -s) := cover_box _

theorem width_le_cover (p : P) : width p ≤ (cover p).1 + (cover p).2 :=
  (width_mono (le_box_cover p)).trans_eq (width_box _)

theorem box_pair : (box (P := ℝ × ℝ)) = LinearMap.id := rfl
theorem cover_pair (p : ℝ × ℝ) : cover p = p := rfl
theorem width_pair (p : ℝ × ℝ) : width p = p.1 + p.2 := rfl

section
variable [IsOrderedAddMonoid P]

theorem cover_add_le (p q : P) : cover (p + q) ≤ cover p + cover q := by
  rw [cover_le, map_add]
  exact add_le_add (le_box_cover _) (le_box_cover _)

theorem cover_add_box (p : P) (t : ℝ × ℝ) :
    cover (p + box t) = cover p + t := by
  apply eq_of_forall_ge_iff
  intro u
  rw [cover_le, ← le_sub_iff_add_le, ← map_sub,
      ← le_sub_iff_add_le, cover_le]

theorem cover_offset (p : P) :
    cover (offset p) = cover p - (width p, 0) := by
  rw [offset_eq, strip_eq, sub_eq_add_neg, ← map_neg, cover_add_box, sub_eq_add_neg]

end

variable {ι : Type}

theorem vol_congr {p q : ι → P} (h : ∀ i, width (p i) = width (q i)) : vol p = vol q := by
  simp only [vol, h]

theorem vol_add_zero {q : ι → P} (h : ∀ i, width (q i) = 0) (p : ι → P) :
    vol (p + q) = vol p :=
  vol_congr fun i => by rw [Pi.add_apply, map_add, h, add_zero]

theorem vol_eq_prod [Fintype ι] (p : ι → P) :
    vol p = ∏ i, max (width (p i)) 0 :=
  finprod_eq_prod_of_fintype _

theorem vol_split [Fintype ι] [DecidableEq ι] (p : ι → P) (i : ι) :
    vol p = max (width (p i)) 0 * ∏ j ∈ Finset.univ.erase i, max (width (p j)) 0 := by
  rw [vol_eq_prod]
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm

variable [Finite ι]

theorem vol_nonneg (p : ι → P) : 0 ≤ vol p := by
  have := Fintype.ofFinite ι
  rw [vol_eq_prod]
  exact Finset.prod_nonneg fun _ _ => le_max_right ..

theorem vol_vanish {p : ι → P} {i : ι} (h : width (p i) ≤ 0) : vol p = 0 := by
  classical
  have := Fintype.ofFinite ι
  rw [vol_split p i, max_eq_right h, zero_mul]

theorem vol_pos_iff (p : ι → P) : 0 < vol p ↔ ∀ i, 0 < width (p i) := by
  constructor
  · intro h i
    exact lt_of_not_ge fun hn => h.ne' (vol_vanish hn)
  · intro h
    have := Fintype.ofFinite ι
    rw [vol_eq_prod]
    exact Finset.prod_pos fun i _ => (h i).trans_le (le_max_left ..)

end OAI.NumberTheory.Langlands.BlochKato.TP.Poles
