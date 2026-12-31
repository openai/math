module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polynomials with real-labelled degrees
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

def degrees : Submonoid ℝ where
  carrier := {x | 0 < x ∧ x ≤ 1}
  one_mem' := ⟨zero_lt_one, le_rfl⟩
  mul_mem' hx hy := ⟨mul_pos hx.1 hy.1,
    (mul_le_of_le_one_right hx.1.le hy.2).trans hx.2⟩

abbrev Deg := ↥degrees

abbrev Blot (X : Type) [AddCommGroup X] := Deg →₀ X

namespace Blot
open Finsupp
variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

def old (x : X) : Blot X := single 1 x

@[simp] lemma old_zero : old (0 : X) = 0 := single_zero _
lemma old_add (x y : X) : old (x + y) = old x + old y := single_add ..

def step (c : Deg) : Deg ↪ Deg :=
  ⟨(c * ·), fun _ _ h => Subtype.ext (mul_left_cancel₀ c.2.1.ne' (congrArg Subtype.val h))⟩

def shift (c : Deg) (f : Blot X) : Blot X := embDomain (step c) f

@[simp] lemma shift_zero (c) : shift c (0 : Blot X) = 0 := embDomain_zero _
lemma shift_add (c) (f g : Blot X) :
    shift c (f + g) = shift c f + shift c g := embDomain_add ..
lemma shift_single (c d) (x : X) :
    shift c (single d x) = single (c * d) x := embDomain_single (step c) ..
lemma shift_old (c) (x : X) : shift c (old x) = single c x := by
  rw [old, shift_single, mul_one]

def bil (b : X → Y → Z) (l : ∀ x x' y, b (x + x') y = b x y + b x' y)
    (r : ∀ x y y', b x (y + y') = b x y + b x y') : X →+ Y →+ Z :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' _ (r x))
    (fun x x' => AddMonoidHom.ext (l x x'))

variable (b : X →+ Y →+ Z)

def ink (f : Blot X) (g : Blot Y) : Blot Z :=
  f.sum (fun c x => g.sum (fun d y => single (c * d) (b x y)))

@[simp] lemma zero_ink (g) : ink b 0 g = 0 := by simp [ink]
@[simp] lemma ink_zero (f) : ink b f 0 = 0 := by simp [ink]

lemma add_ink (f f' g) : ink b (f + f') g = ink b f g + ink b f' g := by
  refine sum_add_index (by simp) ?_
  simp [single_add, Finsupp.sum, Finset.sum_add_distrib]

lemma ink_add (f g g') : ink b f (g + g') = ink b f g + ink b f g' := by
  unfold ink
  rw [← sum_add]
  exact sum_congr (fun _ _ => sum_add_index (by simp) (by simp [single_add]))

lemma single_ink_single (c d x y) :
    ink b (single c x) (single d y) = single (c * d) (b x y) := by
  rw [ink, sum_single_index (by simp), sum_single_index (by simp)]

lemma old_ink_old (x y) : ink b (old x) (old y) = old (b x y) := by
  rw [old, old, single_ink_single, one_mul, old]

lemma old_ink (x g c) : ink b (old x) g c = b x (g c) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g g' h h' => simp [ink_add, h, h']
  | single d y =>
    rw [old, single_ink_single, one_mul, single_apply, single_apply]
    split <;> simp

lemma ink_old (f y c) : ink b f (old y) c = b (f c) y := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => simp [add_ink, h, h']
  | single d x =>
    rw [old, single_ink_single, mul_one, single_apply, single_apply]
    split <;> simp

lemma shift_ink (c f g) : ink b (shift c f) g = shift c (ink b f g) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => simp [shift_add, add_ink, h, h']
  | single d x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' h h' => simp [ink_add, shift_add, h, h']
    | single => rw [shift_single, single_ink_single, single_ink_single, shift_single, mul_assoc]

lemma ink_shift (c f g) : ink b f (shift c g) = shift c (ink b f g) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => simp [shift_add, add_ink, h, h']
  | single d x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' h h' => simp [ink_add, shift_add, h, h']
    | single =>
      rw [shift_single, single_ink_single, single_ink_single, shift_single, mul_left_comm]

lemma support_ink {c f g} (h : c ∈ (ink b f g).support) :
    ∃ d ∈ f.support, ∃ e ∈ g.support, d * e = c := by
  rw [mem_support_iff, ink, sum_apply] at h
  obtain ⟨d, hd, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  dsimp only at h
  rw [sum_apply] at h
  obtain ⟨e, he, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨d, hd, e, he, by by_contra ne; simp [ne] at h⟩

def gauge (r : X → ℝ) (f : Blot X) : ℝ := f.sum (fun c x => (c : ℝ) * r x)

lemma gauge_zero (r : X → ℝ) : gauge r 0 = 0 := by simp [gauge]

lemma gauge_old {r : X → ℝ} (h : r 0 = 0) (x) : gauge r (old x) = r x := by
  rw [gauge, old, sum_single_index (by simp [h])]
  exact one_mul _

lemma gauge_shift (r : X → ℝ) (c : Deg) (f) :
    gauge r (shift c f) = (c : ℝ) * gauge r f := by
  rw [gauge, shift, sum_embDomain, gauge, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

lemma gauge_nonneg {r : X → ℝ} (h : ∀ x, 0 ≤ r x) (f) : 0 ≤ gauge r f :=
  Finset.sum_nonneg fun c _ => mul_nonneg c.2.1.le (h _)

private lemma gauge_sum {r : X → ℝ} (h : r 0 = 0) (f : Blot X) (s)
    (hs : f.support ⊆ s) :
    gauge r f = ∑ c ∈ s, (c : ℝ) * r (f c) :=
  f.sum_of_support_subset hs _ (by simp [h])

lemma gauge_le {r : X → ℝ} {t : Y → ℝ} (hr : r 0 = 0) (ht : t 0 = 0)
    {f : Blot X} {g : Blot Y} (h : ∀ c, r (f c) ≤ t (g c)) :
    gauge r f ≤ gauge t g := by
  rw [gauge_sum hr f (f.support ∪ g.support) Finset.subset_union_left,
    gauge_sum ht g (f.support ∪ g.support) Finset.subset_union_right]
  exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) c.2.1.le

lemma gauge_mul {r : X → ℝ} {t : Y → ℝ} (hr : r 0 = 0) (ht : t 0 = 0)
    {f : Blot X} {g : Blot Y} {a : ℝ} (h : ∀ c, r (f c) = t (g c) * a) :
    gauge r f = gauge t g * a := by
  rw [gauge_sum hr f (f.support ∪ g.support) Finset.subset_union_left,
    gauge_sum ht g (f.support ∪ g.support) Finset.subset_union_right, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [h, mul_assoc]

lemma gauge_add {r : X → ℝ} {t : Y → ℝ} {u : Z → ℝ}
    (hr : r 0 = 0) (ht : t 0 = 0) (hu : u 0 = 0)
    {f : Blot X} {g : Blot Y} {k : Blot Z}
    (h : ∀ c, r (f c) = t (g c) + u (k c)) :
    gauge r f = gauge t g + gauge u k := by
  let S := f.support ∪ (g.support ∪ k.support)
  rw [gauge_sum hr f S Finset.subset_union_left,
    gauge_sum ht g S (Finset.subset_union_left.trans Finset.subset_union_right),
    gauge_sum hu k S (Finset.subset_union_right.trans Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [h, mul_add]

end Blot

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
