module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

/-- A positive-length closed interval within [0,1]. -/
@[ext]
structure Arc where
  l : ℝ
  r : ℝ
  nonneg : 0 ≤ l
  lt : l < r
  le_one : r ≤ 1

namespace Arc

variable (I K : Arc)

def length : ℝ := I.r - I.l

theorem le : I.l ≤ I.r := I.lt.le

theorem l_lt_one : I.l < 1 := I.lt.trans_le I.le_one

theorem l_le_one : I.l ≤ 1 := I.l_lt_one.le

theorem r_pos : 0 < I.r := I.nonneg.trans_lt I.lt

theorem r_nonneg : 0 ≤ I.r := I.r_pos.le

theorem length_pos : 0 < I.length := sub_pos.mpr I.lt

theorem length_le : I.length ≤ 1 :=
  (sub_le_self _ I.nonneg).trans I.le_one

instance : LE Arc := ⟨fun I K => K.l ≤ I.l ∧ I.r ≤ K.r⟩

theorem le_iff : I ≤ K ↔ K.l ≤ I.l ∧ I.r ≤ K.r := Iff.rfl

instance : PartialOrder Arc where
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1, h.2.trans g.2⟩
  le_antisymm _ _ h g := Arc.ext (le_antisymm g.1 h.1) (le_antisymm h.2 g.2)

instance : OrderTop Arc where
  top := ⟨0, 1, le_rfl, zero_lt_one, le_rfl⟩
  le_top I := ⟨I.nonneg, I.le_one⟩

@[simp] theorem l_top : (⊤ : Arc).l = 0 := rfl

@[simp] theorem r_top : (⊤ : Arc).r = 1 := rfl

@[simp] theorem length_top : (⊤ : Arc).length = 1 := sub_zero _

def low {t : ℝ} (p : 0 < t) (q : t ≤ 1) : Arc := ⟨0,t,le_rfl,p,q⟩

def high {t : ℝ} (p : 0 ≤ t) (q : t < 1) : Arc := ⟨t,1,p,q,le_rfl⟩

/-- Reverse the direction of reading. -/
def rev : Arc where
  l := 1 - I.r
  r := 1 - I.l
  nonneg := sub_nonneg.mpr I.le_one
  lt := sub_lt_sub_left I.lt _
  le_one := sub_le_self _ I.nonneg

@[simp] theorem rev_l : I.rev.l = 1 - I.r := rfl
@[simp] theorem rev_r : I.rev.r = 1 - I.l := rfl
@[simp] theorem rev_rev : I.rev.rev = I := by ext <;> simp
@[simp] theorem rev_length : I.rev.length = I.length := by simp [length]
@[simp] theorem rev_top : (⊤ : Arc).rev = ⊤ := by ext <;> simp
@[simp] theorem rev_le_rev : I.rev ≤ K.rev ↔ I ≤ K := by
  simp only [le_iff, rev_l, rev_r, sub_le_sub_iff_left]
  exact and_comm

/-! Mesh -/

def point (n j : ℕ) : ℝ := I.l + j * (I.length / n)

variable {n : ℕ}

theorem mono_point (n) : Monotone (I.point n) := fun _ _ h =>
  add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (div_nonneg I.length_pos.le (Nat.cast_nonneg _))) _

@[simp] theorem point_zero (n) : I.point n 0 = I.l := by simp [point]

theorem point_end (hn : 0 < n) : I.point n n = I.r := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  unfold point
  rw [mul_div_cancel₀ _ hn']
  unfold length
  ring

theorem point_bounds (hn : 0 < n) (j : ℕ) (hj : j ≤ n) :
    I.l ≤ I.point n j ∧ I.point n j ≤ I.r :=
  ⟨(I.point_zero n).symm.le.trans (I.mono_point n (Nat.zero_le _)),
    (I.mono_point n hj).trans (I.point_end hn).le⟩

theorem point_diff (n j) : I.point n (j+1) - I.point n j = I.length / n := by
  unfold point
  push_cast
  ring

/-- The j-th piece of the mesh into n pieces. -/
def mesh (j : Fin n) : Arc where
  l := I.point n j
  r := I.point n (j+1)
  nonneg := I.nonneg.trans (I.point_bounds j.pos _ j.isLt.le).1
  lt := by
    rw [← sub_pos, point_diff]
    exact div_pos I.length_pos (Nat.cast_pos.mpr j.pos)
  le_one := (I.point_bounds j.pos _ (Nat.succ_le_of_lt j.isLt)).2.trans I.le_one

theorem mesh_le (j : Fin n) : I.mesh j ≤ I :=
  ⟨(I.point_bounds j.pos _ j.isLt.le).1,
    (I.point_bounds j.pos _ (Nat.succ_le_of_lt j.isLt)).2⟩

theorem mesh_length (j : Fin n) : (I.mesh j).length = I.length / n := I.point_diff _ _

theorem mesh_length_le (j : Fin n) : (I.mesh j).length ≤ 1 / n := by
  rw [mesh_length]
  exact div_le_div_of_nonneg_right I.length_le (Nat.cast_nonneg _)

theorem sum_mesh_diff {A : Type*} [AddCommGroup A] (f : ℝ → A) (hn : 0 < n) :
    ∑ j : Fin n, (f (I.mesh j).r - f (I.mesh j).l) = f I.r - f I.l := by
  let g : ℕ → A := f ∘ I.point n
  change ∑ j : Fin n, (g (j.val+1) - g j) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => g (j+1) - g j), Finset.sum_range_sub]
  simp [g, point_end I hn]

end Arc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
