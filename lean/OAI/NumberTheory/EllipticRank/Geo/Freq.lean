module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import OAI.NumberTheory.RankCircuits.Cash
public import OAI.NumberTheory.EllipticRank.Housing.Ratio

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open scoped Classical
open Finset
open OAI.NumberTheory.EllipticRank.Housing
open scoped BigOperators

def yn (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem yn_true : yn True = 1 := ite_eq_left trivial
@[simp] theorem yn_false : yn False = 0 := ite_eq_right id
theorem yn_eq_one {p} (h : p) : yn p = 1 := ite_eq_left h
theorem yn_eq_zero {p} (h : ¬ p) : yn p = 0 := ite_eq_right h
theorem yn_mono {p q} (h : p → q) : yn p ≤ yn q := by
  unfold yn; split_ifs <;> simp_all
theorem yn_nonneg (p) : 0 ≤ yn p := by
  unfold yn; split_ifs <;> simp
theorem yn_le_one (p) : yn p ≤ 1 := by
  unfold yn; split_ifs <;> simp
@[simp] theorem yn_not (p) : yn (¬ p) = 1 - yn p := by
  by_cases p <;> simp_all
@[simp] theorem yn_and (p q) : yn (p ∧ q) = yn p * yn q := by
  by_cases p <;> simp_all
theorem yn_or (p q) : yn (p ∨ q) ≤ yn p + yn q := by
  by_cases p <;> by_cases q <;> simp_all

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]

theorem sum_yn (P : α → Prop) [DecidablePred P] :
    ∑ a, yn (P a) = (#{a | P a} : ℝ) := by
  have h (a) : yn (P a) = if P a then 1 else 0 := by
    unfold yn; split_ifs <;> rfl
  simp [h]

theorem sum_yn_card (P : α → Prop) [Fintype {a // P a}] :
    ∑ a, yn (P a) = (Fintype.card {a // P a} : ℝ) := by
  rw [Fintype.card_subtype, sum_yn]

theorem yn_all (P : α → Prop) :
    yn (∀ a, P a) = ∏ a, yn (P a) := by
  by_cases h : ∀ a, P a
  · simp [h]
  · rw [yn_eq_zero h]
    obtain ⟨a,ha⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ a) (yn_eq_zero ha)).symm

theorem yn_ex (P : α → Prop) :
    yn (∃ a, P a) ≤ ∑ a, yn (P a) := by
  by_cases h : ∃ a, P a
  · obtain ⟨a,ha⟩ := h
    exact le_trans (yn_mono fun _ => ha)
      (single_le_sum (f := fun a => yn (P a)) (fun _ _ => yn_nonneg _) (mem_univ a))
  · rw [yn_eq_zero h]
    exact sum_nonneg (fun _ _ => yn_nonneg _)

theorem yn_ex_unique (P : α → Prop) (h : ∀ a b, P a → P b → a=b) :
    yn (∃ a, P a) = ∑ a, yn (P a) := by
  by_cases g : ∃ a, P a
  · rw [yn_eq_one g]
    obtain ⟨a,ha⟩ := g
    rw [sum_eq_single_of_mem a (mem_univ _) (fun b _ ne => yn_eq_zero fun hb => ne (h b a hb ha)),
      yn_eq_one ha]
  · push Not at g
    simp [g]

def freq (P : α → Prop) := 𝔼 a, yn (P a)

variable {P Q : α → Prop}

theorem freq_congr (h : ∀ a, P a ↔ Q a) : freq P = freq Q :=
  congrArg freq (funext (fun a => propext (h a)))

theorem freq_mono (h : ∀ a, P a → Q a) : freq P ≤ freq Q :=
  expect_le_expect (fun a _ => yn_mono (h a))

theorem freq_nonneg (P : α → Prop) : 0 ≤ freq P :=
  expect_nonneg (fun _ _ => yn_nonneg _)

theorem freq_le_one [Nonempty α] (P : α → Prop) : freq P ≤ 1 :=
  expect_le univ_nonempty fun _ _ => yn_le_one _

@[simp] theorem freq_true [Nonempty α] : freq (fun _ : α => True) = 1 := by simp [freq]

@[simp] theorem freq_false : freq (fun _ : α => False) = 0 := by simp [freq]

theorem freq_or (P Q : α → Prop) :
    freq (fun a => P a ∨ Q a) ≤ freq P + freq Q := by
  unfold freq
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ => yn_or _ _

@[simp] theorem freq_not [Nonempty α] (P : α → Prop) :
    freq (fun a => ¬ P a) = 1 - freq P := by
  simp [freq, expect_sub_distrib]

theorem freq_exists (P : β → α → Prop) :
    freq (fun a => ∃ b, P b a) ≤ ∑ b, freq (P b) := by
  unfold freq
  exact (expect_le_expect (fun a _ => yn_ex (fun b => P b a))).trans_eq (expect_sum_comm ..)

theorem freq_exists_le (P : β → α → Prop) {r : ℝ} (h : ∀ b, freq (P b) ≤ r) :
    freq (fun a => ∃ b, P b a) ≤ Fintype.card β * r :=
  (freq_exists P).trans (by simpa using sum_le_sum (s := univ) (fun b _ => h b))

theorem freq_exists_eq (P : β → α → Prop) (h : ∀ a b c, P b a → P c a → b=c) :
    freq (fun a => ∃ b, P b a) = ∑ b, freq (P b) := by
  unfold freq
  exact (expect_congr rfl (fun a _ => yn_ex_unique _ (h a))).trans (expect_sum_comm ..)

theorem freq_equiv (e : α ≃ β) {Q : β → Prop} (h : ∀ a, P a ↔ Q (e a)) :
    freq P = freq Q :=
  Fintype.expect_equiv e _ _ fun a => congrArg yn (propext (h a))

theorem card_mul_freq (P : α → Prop) [Fintype {a // P a}] :
    Fintype.card α * freq P = (Fintype.card {a // P a} : ℝ) := by
  rw [freq, Fintype.card_mul_expect, sum_yn_card]

theorem freq_prod (P : α × β → Prop) :
    freq P = 𝔼 a, freq fun b => P (a,b) := by
  unfold freq
  simpa using expect_product univ univ (fun p => yn (P p))

theorem freq_pi [DecidableEq ι] (P : ι → α → Prop) :
    freq (fun f : ι → α => ∀ i, P i (f i)) = ∏ i, freq (P i) := by
  simp only [freq, yn_all, Fintype.expect_eq_sum_div_card, prod_div_distrib,
    prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
  rw [Fintype.prod_sum]

theorem freq_eval [DecidableEq ι] [Nonempty α] (i : ι) (P : α → Prop) :
    freq (fun f : ι → α => P (f i)) = freq P := by
  let Q j (a : α) := j = i → P a
  rw [freq_congr (Q := fun f => ∀ j, Q j (f j)) (by simp [Q]), freq_pi,
    prod_eq_single_of_mem i (mem_univ _) (by intro j _ ne; simp [Q, ne])]
  apply freq_congr
  simp [Q]

end OAI.NumberTheory.EllipticRank.Geo
