module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Arithmetic of finite shifts of extended reals

Some helpers for cost proofs.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

variable {a b : EReal} {x y : ℝ}

lemma sub_coe_le : a - ↑x ≤ b ↔ a ≤ b + ↑x :=
  EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))

lemma le_sub_coe : a ≤ b - ↑x ↔ a + ↑x ≤ b :=
  EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))

lemma sub_coe_le_coe : a - ↑x ≤ ↑y ↔ a ≤ ↑(y+x) := by rw [sub_coe_le, EReal.coe_add]

lemma add_coe_le_coe : a + ↑x ≤ ↑y ↔ a ≤ ↑(y-x) := by rw [← le_sub_coe, EReal.coe_sub]

lemma coe_le_sub_coe : ↑x ≤ a - ↑y ↔ ↑(x+y) ≤ a := by rw [le_sub_coe, EReal.coe_add]

lemma coe_le_add_coe : ↑x ≤ a + ↑y ↔ ↑(x-y) ≤ a := by rw [← sub_coe_le, EReal.coe_sub]

lemma add_coe_add (a : EReal) (x y : ℝ) : a + ↑x + ↑y = a + ↑(x+y) := by
  rw [add_assoc, EReal.coe_add]

lemma add_coe_sub (a : EReal) (x y : ℝ) : a + ↑x - ↑y = a + ↑(x-y) := by
  rw [show a + ↑x - ↑y = a + ↑x + -(↑y : EReal) from rfl, ← EReal.coe_neg, add_coe_add,
    ← sub_eq_add_neg]

lemma sub_coe_eq_add (a : EReal) (x : ℝ) : a - ↑x = a + ↑(-x) := by
  rw [EReal.coe_neg]; rfl

lemma sub_coe_add (a : EReal) (x y : ℝ) : a - ↑x + ↑y = a + ↑(y-x) := by
  rw [sub_coe_eq_add, add_coe_add, sub_eq_add_neg, add_comm (-x)]

lemma sub_coe_sub (a : EReal) (x y : ℝ) : a - ↑x - ↑y = a - ↑(x+y) := by
  rw [sub_coe_eq_add a x, add_coe_sub, sub_coe_eq_add, neg_add, sub_eq_add_neg]

lemma sub_coe_le_sub_coe : a - ↑x ≤ b - ↑y ↔ a ≤ b + ↑(x-y) := by
  rw [sub_coe_le, sub_coe_add]

lemma add_coe_le_add_coe : a + ↑x ≤ b + ↑y ↔ a ≤ b + ↑(y-x) := by
  rw [← le_sub_coe, add_coe_sub]

lemma add_coe_add_coe (a b : EReal) (x y : ℝ) :
    a + ↑x + (b + ↑y) = (a+b) + ↑(x+y) := by
  rw [add_add_add_comm, EReal.coe_add]

lemma sub_coe_sub_coe (a b : EReal) (x y : ℝ) :
    a - ↑x + (b - ↑y) = (a+b) - ↑(x+y) := by
  rw [sub_coe_eq_add, sub_coe_eq_add, add_coe_add_coe, sub_coe_eq_add, neg_add]

lemma coe_mul_add_coe (c : ℝ) (a : EReal) (x : ℝ) :
    ↑c * (a + ↑x) = ↑c * a + ↑(c*x) := by
  rcases lt_trichotomy c 0 with h|rfl|h
  · cases a <;> simp [EReal.coe_mul_bot_of_neg h, EReal.coe_mul_top_of_neg h,
      ← EReal.coe_mul, ← EReal.coe_add, mul_add]
  · simp
  · cases a <;> simp [EReal.coe_mul_bot_of_pos h, EReal.coe_mul_top_of_pos h,
      ← EReal.coe_mul, ← EReal.coe_add, mul_add]

lemma coe_mul_sub_coe (c : ℝ) (a : EReal) (x : ℝ) :
    ↑c * (a - ↑x) = ↑c * a - ↑(c*x) := by
  rw [sub_coe_eq_add, coe_mul_add_coe, mul_neg, sub_coe_eq_add]

lemma sub_coe_ne_bot : a - ↑x ≠ ⊥ ↔ a ≠ ⊥ := by
  cases a <;> simp [← EReal.coe_sub]

lemma sub_coe_ne_top : a - ↑x ≠ ⊤ ↔ a ≠ ⊤ := by
  cases a <;> simp [← EReal.coe_sub]

variable {ι : Type*} [TopologicalSpace ι] {f : ι → EReal} {g : ι → ℝ}

lemma lsc_add_coe (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous (fun i => f i + ↑(g i)) :=
  hf.add' ((EReal.continuous_coe_iff.mpr hg).lowerSemicontinuous) fun _ =>
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

lemma lsc_sub_coe (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous (fun i => f i - ↑(g i)) := by
  simp only [sub_coe_eq_add]
  exact lsc_add_coe hf hg.neg

end OAI.NumberTheory.Langlands.EN
