module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Exact diamonds

An exact diamond for a degree is a pair of regular elements at which
supermodularity is equality. This file gives a calculus to create further
exact diamonds and transport the interval degrees under transposition.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR

variable {L : Type*} [RankLat L]

/-- An exact diamond. -/
structure Diamond (D : Degree L) (x y : L) : Prop where
  left : D.reg x
  right : D.reg y
  eq : D.d x + D.d y = D.d (x ⊓ y) + D.d (x ⊔ y)

namespace Diamond

variable {D : Degree L} {x y z : L}

theorem inf (h : D.Diamond x y) : D.reg (x ⊓ y) :=
  D.reg_inf h.left h.right

theorem sup (h : D.Diamond x y) : D.reg (x ⊔ y) :=
  D.reg_sup h.left h.right

theorem symm (h : D.Diamond x y) : D.Diamond y x :=
  ⟨h.right, h.left, by rw [add_comm, h.eq, inf_comm, sup_comm]⟩

theorem of_le (hx : D.reg x) (h : x ≤ y) (hy : D.reg y) : D.Diamond x y :=
  ⟨hx, hy, by rw [inf_eq_left.mpr h, sup_eq_right.mpr h]⟩

/-- The associator identity for defects, in its vanishing form. -/
theorem assoc (h : x ≤ z) :
    D.Diamond x y ∧ D.Diamond (x ⊔ y) z ↔
    D.Diamond y z ∧ D.Diamond x (y ⊓ z) := by
  have hi : x ⊓ (y ⊓ z) = x ⊓ y := by
    rw [← inf_assoc, inf_eq_left.mpr (inf_le_left.trans h)]
  have hs : x ⊔ y ⊔ z = y ⊔ z := by
    rw [sup_assoc, sup_eq_right.mpr (h.trans le_sup_right)]
  constructor
  · rintro ⟨a, b⟩
    have h₁ := D.supermod a.right b.right
    have h₂ := D.supermod a.left (D.reg_inf a.right b.right)
    have h₃ := b.eq
    rw [hi] at h₂
    rw [sup_inf_assoc_of_le _ h, hs] at h₃
    refine ⟨⟨a.right, b.right, ?_⟩, ⟨a.left, D.reg_inf a.right b.right, ?_⟩⟩
    · cash only [h₁,h₂,h₃,a.eq]
    · rw [hi]
      cash only [h₁,h₂,h₃,a.eq]
  · rintro ⟨a, b⟩
    have h₁ := D.supermod b.left a.left
    have h₂ := D.supermod (D.reg_sup b.left a.left) a.right
    have h₃ := b.eq
    rw [hi] at h₃
    rw [sup_inf_assoc_of_le _ h, hs] at h₂
    refine ⟨⟨b.left, a.left, ?_⟩, ⟨D.reg_sup b.left a.left, a.right, ?_⟩⟩
    · cash only [h₁,h₂,h₃,a.eq]
    · rw [sup_inf_assoc_of_le _ h, hs]
      cash only [h₁,h₂,h₃,a.eq]

theorem shrink_left (h : D.Diamond x y) (hz : D.reg z)
    (lo : x ⊓ y ≤ z) (hi : z ≤ x) : D.Diamond z y :=
  ((assoc hi).mpr
    ⟨h.symm, (of_le h.symm.inf (by rwa [inf_comm]) hz).symm⟩).1

theorem shrink_right (h : D.Diamond x y) (hz : D.reg z)
    (lo : x ⊓ y ≤ z) (hi : z ≤ y) : D.Diamond x z :=
  (h.symm.shrink_left hz (by rwa [inf_comm]) hi).symm

theorem grow_left (h : D.Diamond x y) (hz : D.reg z)
    (lo : x ≤ z) (hi : z ≤ x ⊔ y) : D.Diamond z y :=
  ((assoc lo).mp ⟨h, (of_le hz hi h.sup).symm⟩).1.symm

theorem grow_right (h : D.Diamond x y) (hz : D.reg z)
    (lo : y ≤ z) (hi : z ≤ x ⊔ y) : D.Diamond x z :=
  (h.symm.grow_left hz lo (by rwa [sup_comm])).symm

variable {a b : L}

theorem shrink (h : D.Diamond a b) (hx : D.reg x) (xl : a ⊓ b ≤ x) (xh : x ≤ a)
    (hy : D.reg y) (yl : a ⊓ b ≤ y) (yh : y ≤ b) : D.Diamond x y :=
  (h.shrink_left hx xl xh).shrink_right hy ((inf_le_inf xh le_rfl).trans yl) yh

theorem grow (h : D.Diamond a b) (hx : D.reg x) (xl : a ≤ x) (xh : x ≤ a ⊔ b)
    (hy : D.reg y) (yl : b ≤ y) (yh : y ≤ a ⊔ b) : D.Diamond x y :=
  (h.grow_left hx xl xh).grow_right hy yl (yh.trans (sup_le_sup xl le_rfl))

/-- A braid: given `x ≤ a`, `y ≤ b` and exactness for the two crossed
pairs, get exactness for the join / meet. (E.g., box vs. cross.) -/
theorem braid (h : D.Diamond x b) (k : D.Diamond y a)
    (hx : x ≤ a) (hy : y ≤ b) : D.Diamond (x ⊔ y) (a ⊓ b) := by
  have h₁ := h.shrink_right (D.reg_inf k.right h.right) (inf_le_inf hx le_rfl) inf_le_right
  have h₂ := k.grow_left (D.reg_sup h.left k.left) le_sup_right
    (sup_le (hx.trans le_sup_right) le_sup_left)
  refine ((assoc le_sup_left).mp ⟨h₁, ?_⟩).1.symm
  refine (h₂.shrink_right h₁.sup ?_ (sup_le hx inf_le_left)).symm
  rw [sup_inf_assoc_of_le _ hx, inf_comm y a]
  exact sup_le_sup le_rfl (inf_le_inf le_rfl hy)

/-- Regularity transports under diamond transposition. -/
theorem reg_sup_iff (h : D.Diamond a b) (lo : a ⊓ b ≤ x) (hi : x ≤ a) :
    D.reg (x ⊔ b) ↔ D.reg x := by
  refine ⟨fun hx => ?_, fun hx => D.reg_sup hx h.right⟩
  have k := D.reg_inf hx h.left
  rwa [sup_inf_assoc_of_le _ hi, inf_comm, sup_eq_left.mpr lo] at k

theorem reg_inf_iff (h : D.Diamond a b) (lo : b ≤ y) (hi : y ≤ a ⊔ b) :
    D.reg (a ⊓ y) ↔ D.reg y := by
  refine ⟨fun hy => ?_, D.reg_inf h.left⟩
  have k := D.reg_sup hy h.right
  rwa [inf_comm, inf_sup_assoc_of_le _ lo, inf_eq_left.mpr hi] at k

theorem d_join (h : D.Diamond a b)
    (hx : D.reg x) (xl : a ⊓ b ≤ x) (xh : x ≤ a)
    (hy : D.reg y) (yl : a ⊓ b ≤ y) (yh : y ≤ b) :
    D.d (x ⊔ y) = D.d x + D.d y - D.d (a ⊓ b) := by
  rw [(h.shrink hx xl xh hy yl yh).eq, (inf_le_inf xh yh).antisymm (le_inf xl yl)]
  abel

theorem d_sup (h : D.Diamond a b) (hx : D.reg x) (lo : a ⊓ b ≤ x) (hi : x ≤ a) :
    D.d (x ⊔ b) - D.d b = D.d x - D.d (a ⊓ b) := by
  rw [h.d_join hx lo hi h.right inf_le_right le_rfl]
  abel

theorem d_inf (h : D.Diamond a b) (hy : D.reg y) (lo : b ≤ y) (hi : y ≤ a ⊔ b) :
    D.d (a ⊓ y) - D.d (a ⊓ b) = D.d y - D.d b := by
  rw [← h.d_sup (D.reg_inf h.left hy) (inf_le_inf le_rfl lo) inf_le_left,
    inf_comm a y, inf_sup_assoc_of_le _ lo, inf_eq_left.mpr hi]

theorem shift (h : D.Diamond x y) (s : ℝ) : (D.shift s).Diamond x y := by
  refine ⟨h.left, h.right, ?_⟩
  rw [D.d_shift h.left, D.d_shift h.right, D.d_shift h.inf, D.d_shift h.sup,
    add_add_add_comm, add_add_add_comm (D.d (x ⊓ y)), h.eq,
    ← mul_add, ← mul_add, len_val]

theorem scale (h : D.Diamond x y) (c : ℝ) : (D.scale c).Diamond x y := by
  refine ⟨h.left, h.right, ?_⟩
  simp only [d_scale_eq, ← mul_add, h.eq]

end Diamond
end OAI.NumberTheory.BSD.Degree
