module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Tensor and moments of multisets
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset
open Extensions

variable {α β : Type*}

section tensor

variable [Mul α] (s t u : Multiset α) (a : α)

@[simp]
lemma zero_tensor : tensor 0 s = 0 :=
  zero_bind _

@[simp]
lemma tensor_zero : s.tensor 0 = 0 := by
  simp [tensor]

@[simp]
lemma add_tensor : (s + t).tensor u = s.tensor u + t.tensor u :=
  add_bind _ _ _

@[simp]
lemma tensor_add : s.tensor (t + u) = s.tensor t + s.tensor u := by
  simp [tensor]

@[simp]
lemma cons_tensor : (a ::ₘ s).tensor t = t.map (a * ·) + s.tensor t :=
  cons_bind _ _ _

@[simp]
lemma tensor_cons : s.tensor (a ::ₘ t) = s.map (· * a) + s.tensor t := by
  simp [tensor, bind_cons]

@[simp]
lemma singleton_tensor : tensor {a} s = s.map (a * ·) :=
  singleton_bind _ _

@[simp]
lemma tensor_singleton : s.tensor {a} = s.map (· * a) := by
  simp [tensor]

@[simp]
lemma card_tensor : (s.tensor t).card = s.card * t.card := by
  simp [tensor]

lemma mem_tensor {s t : Multiset α} {a : α} :
    a ∈ s.tensor t ↔ ∃ x ∈ s, ∃ y ∈ t, x * y = a := by
  simp only [tensor, mem_bind, mem_map]

lemma tensor_eq_map_product :
    s.tensor t = (s ×ˢ t).map (fun p ↦ p.1 * p.2) := by
  simp only [tensor, SProd.sprod, product, Multiset.map_bind, map_map]
  rfl

lemma map_tensor [Mul β] (f : α → β) (hf : ∀ x y, f (x * y) = f x * f y) :
    (s.tensor t).map f = (s.map f).tensor (t.map f) := by
  simp only [tensor, Multiset.map_bind, Multiset.bind_map, map_map, Function.comp_def, hf]

end tensor

lemma tensor_comm [CommMagma α] (s t : Multiset α) : s.tensor t = t.tensor s := by
  unfold tensor
  rw [bind_map_comm]
  simp only [mul_comm]

lemma tensor_assoc [Semigroup α] (s t u : Multiset α) :
    (s.tensor t).tensor u = s.tensor (t.tensor u) := by
  simp only [tensor, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, map_map, Function.comp_def, mul_assoc]

@[simp]
lemma sum_tensor [NonUnitalNonAssocSemiring α] (s t : Multiset α) :
    (s.tensor t).sum = s.sum * t.sum := by
  simp only [tensor, sum_bind, sum_map_mul_left (f := fun x : α ↦ x),
    sum_map_mul_right (f := fun x : α ↦ x), map_id']

lemma map_mul_tensor [Semigroup α] (s t : Multiset α) (a : α) :
    (s.map (a * ·)).tensor t = (s.tensor t).map (a * ·) := by
  simpa only [singleton_tensor] using tensor_assoc {a} s t

section

variable [Semiring α] (s t : Multiset α) (a : α) (k : ℕ)

@[simp]
lemma zero_powerSum : (0 : Multiset α).powerSum k = 0 := by
  simp [powerSum]

@[simp]
lemma cons_powerSum : (a ::ₘ s).powerSum k = a ^ k + s.powerSum k := by
  simp [powerSum]

@[simp]
lemma singleton_powerSum : powerSum {a} k = a ^ k := by
  simp [powerSum]

@[simp]
lemma add_powerSum : (s + t).powerSum k = s.powerSum k + t.powerSum k := by
  simp [powerSum]

@[simp]
lemma powerSum_zero : s.powerSum 0 = s.card := by
  simp [powerSum]

@[simp]
lemma powerSum_one : s.powerSum 1 = s.sum := by
  simp [powerSum]

lemma powerSum_map_pow (n : ℕ) : (s.map (· ^ n)).powerSum k = s.powerSum (n * k) := by
  simp only [powerSum, map_map, Function.comp_def, pow_mul]

lemma powerSum_map [Semiring β] {F : Type*} [FunLike F α β] [RingHomClass F α β] (f : F) :
    (s.map f).powerSum k = f (s.powerSum k) := by
  simp [powerSum, map_multiset_sum]

end

section

variable [CommSemiring α] (s t : Multiset α) (a : α) (k : ℕ)

@[simp]
lemma powerSum_tensor : (s.tensor t).powerSum k = s.powerSum k * t.powerSum k := by
  rw [powerSum, map_tensor s t (· ^ k) (fun x y ↦ mul_pow x y k), sum_tensor]
  rfl

lemma powerSum_map_mul : (s.map (a * ·)).powerSum k = a ^ k * s.powerSum k := by
  simpa using powerSum_tensor {a} s k

end

section

variable [DivisionSemiring α] (s t : Multiset α) (a : α) (k : ℤ)

@[simp]
lemma zero_zpowerSum : (0 : Multiset α).zpowerSum k = 0 := by
  simp [zpowerSum]

@[simp]
lemma cons_zpowerSum : (a ::ₘ s).zpowerSum k = a ^ k + s.zpowerSum k := by
  simp [zpowerSum]

@[simp]
lemma singleton_zpowerSum : zpowerSum {a} k = a ^ k := by
  simp [zpowerSum]

@[simp]
lemma add_zpowerSum : (s + t).zpowerSum k = s.zpowerSum k + t.zpowerSum k := by
  simp [zpowerSum]

@[simp]
lemma zpowerSum_zero : s.zpowerSum 0 = s.card := by
  simp [zpowerSum]

@[simp]
lemma zpowerSum_one : s.zpowerSum 1 = s.sum := by
  simp [zpowerSum]

lemma zpowerSum_map_zpow (n : ℤ) : (s.map (· ^ n)).zpowerSum k = s.zpowerSum (n * k) := by
  simp only [zpowerSum, map_map, Function.comp_def, zpow_mul]

lemma zpowerSum_map [DivisionSemiring β] {F : Type*} [FunLike F α β] [RingHomClass F α β] (f : F) :
    (s.map f).zpowerSum k = f (s.zpowerSum k) := by
  simp [zpowerSum, map_multiset_sum, map_zpow₀]

end

section

variable [Semifield α] (s t : Multiset α) (a : α) (k : ℤ)

@[simp]
lemma zpowerSum_tensor : (s.tensor t).zpowerSum k = s.zpowerSum k * t.zpowerSum k := by
  rw [zpowerSum, map_tensor s t (· ^ k) (fun x y ↦ mul_zpow x y k), sum_tensor]
  rfl

lemma zpowerSum_map_mul : (s.map (a * ·)).zpowerSum k = a ^ k * s.zpowerSum k := by
  simpa using zpowerSum_tensor {a} s k

end

@[simp]
lemma zpowerSum_natCast [DivisionSemiring α] (s : Multiset α) (k : ℕ) :
    s.zpowerSum (k : ℤ) = s.powerSum k := by
  simp [zpowerSum, powerSum]

end OAI.NumberTheory.Langlands.Extensions.Multiset
