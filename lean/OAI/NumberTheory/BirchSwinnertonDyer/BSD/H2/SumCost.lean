module

public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith

/-!
# Cost arithmetic

Scoped `OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2`: positive-real module action on extended costs.
No negative scaling, no subtraction of costs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open scoped NNReal

scoped instance : SMul ℝ≥0 (WithTop ℝ) where
  smul a := WithTop.recTopCoe (if a = 0 then 0 else ⊤) (fun x => ↑((a:ℝ) * x))

/-- Pushing the finite-value coercion out. The reverse direction across
multiplication requires the scalar slot to be a nonnegative real. -/
theorem Cost.smul_coe (a : ℝ≥0) (x : ℝ) :
    a • (x : WithTop ℝ) = ↑((a:ℝ) * x) := rfl

variable {a : ℝ≥0}

theorem Cost.smul_top (ha : a ≠ 0) :
    a • (⊤ : WithTop ℝ) = ⊤ := _root_.ite_eq_right ha

theorem zero_smul_cost (x : WithTop ℝ) : (0:ℝ≥0) • x = 0 := by
  cases x
  · exact _root_.ite_eq_left rfl
  simp [Cost.smul_coe]

scoped instance : Module ℝ≥0 (WithTop ℝ) where
  zero_smul := zero_smul_cost
  one_smul x := by
    cases x
    · exact Cost.smul_top one_ne_zero
    simp [Cost.smul_coe]
  smul_zero a := by
    change a • ((0:ℝ) : WithTop ℝ) = 0
    rw [Cost.smul_coe, mul_zero, WithTop.coe_zero]
  smul_add a x y := by
    by_cases ha : a = 0
    · simp [ha, zero_smul_cost]
    cases x
    · simp [Cost.smul_top ha]
    cases y
    · simp [Cost.smul_top ha]
    rw [← WithTop.coe_add, Cost.smul_coe, Cost.smul_coe, Cost.smul_coe, mul_add, WithTop.coe_add]
  add_smul a b x := by
    by_cases ha : a = 0
    · simp [ha, zero_smul_cost]
    cases x
    · rw [Cost.smul_top ha, Cost.smul_top (by simp [ha]), WithTop.top_add]
    rw [Cost.smul_coe, Cost.smul_coe, Cost.smul_coe, NNReal.coe_add, add_mul, WithTop.coe_add]
  mul_smul a b x := by
    cases x
    · by_cases hb : b = 0
      · rw [hb, mul_zero, zero_smul_cost]
        change _ = a • ((0:ℝ) : WithTop ℝ)
        rw [Cost.smul_coe, mul_zero, WithTop.coe_zero]
      rw [Cost.smul_top hb]
      by_cases ha : a = 0
      · rw [ha, zero_mul]
      rw [Cost.smul_top ha, Cost.smul_top (mul_ne_zero ha hb)]
    rw [Cost.smul_coe, Cost.smul_coe, Cost.smul_coe, NNReal.coe_mul, mul_assoc]

scoped instance : PosSMulStrictMono ℝ≥0 (WithTop ℝ) where
  smul_lt_smul_of_pos_left := by
    intro a ha x y h
    cases x
    · exact (not_top_lt h).elim
    cases y
    · rw [Cost.smul_top ha.ne', Cost.smul_coe]
      exact WithTop.coe_lt_top _
    rw [Cost.smul_coe, Cost.smul_coe, WithTop.coe_lt_coe]
    exact mul_lt_mul_of_pos_left (WithTop.coe_lt_coe.mp h) ha

scoped instance : SMulPosMono ℝ≥0 (WithTop ℝ) where
  smul_le_smul_of_nonneg_right := by
    intro x hx a b hab
    obtain ⟨c,rfl⟩ := exists_add_of_le hab
    rw [add_smul]
    exact le_add_of_nonneg_right (smul_nonneg c.coe_nonneg hx)

namespace Cost

variable {x y z : WithTop ℝ} {r s : ℝ}

theorem smul_eq_top :
    a • x = ⊤ ↔ a ≠ 0 ∧ x = ⊤ := by
  by_cases ha : a = 0
  · rw [ha, zero_smul]
    simp
  cases x
  · simp [ha, smul_top]
  simp [smul_coe]

theorem smul_ne_top (hx : x ≠ ⊤) : a • x ≠ ⊤ := by simp [smul_eq_top, hx]

theorem smul_le (h : x ≤ y) (a : ℝ≥0) : a • x ≤ a • y :=
  smul_le_smul_of_nonneg_left h zero_le

theorem smul_le_iff (ha : a ≠ 0) : a • x ≤ a • y ↔ x ≤ y :=
  smul_le_smul_iff_of_pos_left (pos_iff_ne_zero.2 ha)

theorem nn_smul_coe (hr : 0 ≤ r) (s : ℝ) :
    r.toNNReal • (s : WithTop ℝ) = ↑(r * s) := by
  rw [smul_coe, Real.coe_toNNReal _ hr]

theorem get (hx : x ≠ ⊤) : ∃ r : ℝ, x = ↑r := by cases x <;> simp_all

theorem between (h : x < y) : ∃ r : ℝ, x < ↑r ∧ ↑r < y := by
  obtain ⟨z,h₁,h₂⟩ := exists_between h
  obtain ⟨r,rfl,_⟩ := WithTop.lt_iff_exists_coe.mp h₂
  exact ⟨r,h₁,h₂⟩

theorem below (x : WithTop ℝ) : ∃ r : ℝ, ↑r < x := by
  cases x
  · exact ⟨0, WithTop.coe_lt_top _⟩
  simpa using exists_lt (_ : ℝ)

/-- For `x ≤ y`, reduce left side to a strict real lower bound. -/
theorem lower (h : ∀ r : ℝ, ↑r < x → ↑r ≤ y) : x ≤ y := by
  by_contra! e
  obtain ⟨r,h₁,h₂⟩ := between e
  exact h₁.not_ge (h r h₂)

/-- For `x ≤ y`, assume right side is a real number. -/
theorem upper (h : ∀ r : ℝ, y = ↑r → x ≤ ↑r) : x ≤ y := by
  cases y
  · exact le_top
  exact h _ rfl

theorem coe_lt_add (h : ↑r < x + y) :
    ∃ t u : ℝ, ↑t < x ∧ ↑u < y ∧ r < t+u := by
  cases x
  · obtain ⟨u,hu⟩ := below y
    exact ⟨r-u+1,u,WithTop.coe_lt_top _,hu,by linarith⟩
  case coe s =>
    rw [← WithTop.add_lt_add_iff_left (WithTop.coe_ne_top (a := -s)),
      ← add_assoc, ← WithTop.coe_add, ← WithTop.coe_add,
      neg_add_cancel, WithTop.coe_zero, zero_add] at h
    obtain ⟨u,h₁,h₂⟩ := between h
    rw [WithTop.coe_lt_coe] at h₁
    exact ⟨(s+r-u)/2,u,WithTop.coe_lt_coe.mpr (by linarith),h₂,by linarith⟩

theorem coe_lt_smul (h : ↑r < a • x) :
    ∃ t : ℝ, ↑t < x ∧ r < (a:ℝ)*t := by
  by_cases ha : a = 0
  · obtain ⟨t,ht⟩ := below x
    refine ⟨t, ht, ?_⟩
    simpa [ha] using h
  have ha' : 0 < (a:ℝ) := (pos_iff_ne_zero.2 ha : 0 < a)
  have h' : ↑(r/(a:ℝ)) < x := by
    by_contra! hx
    have h'' := smul_le hx a
    rw [smul_coe, mul_div_cancel₀ _ ha'.ne'] at h''
    exact h.not_ge h''
  obtain ⟨t,h₁,h₂⟩ := between h'
  exact ⟨t,h₂,(div_lt_iff₀' ha').mp (WithTop.coe_lt_coe.mp h₁)⟩

theorem lower_add (h : ∀ t u : ℝ, ↑t < x → ↑u < y → ↑(t+u) ≤ z) :
    x + y ≤ z := by
  refine lower fun r hr => ?_
  obtain ⟨t,u,ht,hu,h'⟩ := coe_lt_add hr
  exact (WithTop.coe_le_coe.mpr h'.le).trans (h t u ht hu)

theorem lower_smul (h : ∀ t : ℝ, ↑t < x → ↑((a:ℝ)*t) ≤ y) :
    a • x ≤ y := by
  refine lower fun r hr => ?_
  obtain ⟨t,ht,h'⟩ := coe_lt_smul hr
  exact (WithTop.coe_le_coe.mpr h'.le).trans (h t ht)

theorem upper_add (h : ∀ t u : ℝ, x = ↑t → y = ↑u → z ≤ ↑(t+u)) :
    z ≤ x + y := by
  cases x
  · simp
  cases y
  · simp
  exact h _ _ rfl rfl

theorem upper_smul (ha : a ≠ 0) (h : ∀ t : ℝ, x = ↑t → y ≤ ↑((a:ℝ)*t)) :
    y ≤ a • x := by
  cases x
  · rw [smul_top ha]
    exact le_top
  exact h _ rfl

theorem lower_lin {b : ℝ≥0}
    (h : ∀ t u : ℝ, ↑t < x → ↑u < y → ↑((a:ℝ)*t + (b:ℝ)*u) ≤ z) :
    a • x + b • y ≤ z := by
  refine lower_add fun t u ht hu => ?_
  obtain ⟨t',ht',ht''⟩ := coe_lt_smul ht
  obtain ⟨u',hu',hu''⟩ := coe_lt_smul hu
  exact (WithTop.coe_le_coe.mpr (add_lt_add ht'' hu'').le).trans (h t' u' ht' hu')

theorem upper_lin {b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ t u : ℝ, x = ↑t → y = ↑u → z ≤ ↑((a:ℝ)*t + (b:ℝ)*u)) :
    z ≤ a • x + b • y := by
  cases x
  · simp [smul_top ha]
  cases y
  · simp [smul_top hb]
  exact h _ _ rfl rfl

end Cost
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
