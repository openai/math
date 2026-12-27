module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Base
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count
open BSDSpec.P8.Law Function Finset
open Module (finrank)
open scoped BigOperators

namespace Engine
variable (q : ℕ) [Fact q.Prime]

/-! Shared utilities for normalized finite means. `av` is average
over all elements, avoiding having to keep track of particular
choices of finite enumerations of the types. -/

lemma q2 : 2 ≤ (q : ℝ) := by
  exact_mod_cast (Fact.out : q.Prime).two_le

lemma q1 : 1 < (q : ℝ) := one_lt_two.trans_le (q2 q)

lemma qp : 0 < (q : ℝ) := zero_lt_one.trans (q1 q)

lemma qnz : (q : ℝ) ≠ 0 := (qp q).ne'

lemma spaceCard (V : Type*) [AddCommGroup V] [Module (ZMod q) V] [Finite V] :
    (Nat.card V : ℝ) = (q : ℝ) ^ finrank (ZMod q) V := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod q), Nat.card_zmod, Nat.cast_pow]

variable {A B : Type*}

def av (f : A → ℝ) : ℝ := (∑ᶠ x, f x) / Nat.card A

lemma av_eq [Fintype A] (f : A → ℝ) :
    av f = 𝔼 x, f x := by
  simp [av, expect_eq_sum_div_card, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]

lemma av_congr {f g : A → ℝ} (h : ∀ a, f a = g a) : av f = av g := congrArg _ (funext h)

variable [Finite A] [Finite B]

@[simp] lemma av_const [Nonempty A] (c : ℝ) : av (fun _ : A => c) = c := by
  let := Fintype.ofFinite A
  rw [av_eq, Fintype.expect_const]

lemma av_add (f g : A → ℝ) :
    av (fun x => f x + g x) = av f + av g := by
  let := Fintype.ofFinite A
  rw [av_eq, av_eq, av_eq, expect_add_distrib]

lemma av_sub (f g : A → ℝ) :
    av (fun x => f x - g x) = av f - av g := by
  let := Fintype.ofFinite A
  rw [av_eq, av_eq, av_eq, expect_sub_distrib]

lemma av_mul (f : A → ℝ) (c : ℝ) :
    av (fun x => f x * c) = av f * c := by
  let := Fintype.ofFinite A
  rw [av_eq, av_eq, expect_mul]

lemma av_equiv (e : A ≃ B) {f : A → ℝ} {g : B → ℝ}
    (h : ∀ a, f a = g (e a)) : av f = av g := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  rw [av_eq, av_eq]
  exact Fintype.expect_equiv e _ _ h

lemma av_comp (e : A ≃ B) (f : B → ℝ) : av (fun a => f (e a)) = av f :=
  av_equiv e fun _ => rfl

lemma av_prod (f : A × B → ℝ) :
    av f = av (fun a => av (fun b => f (a,b))) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  simp only [av_eq]
  rw [← expect_product, univ_product_univ]

lemma av_comm (f : A → B → ℝ) :
    av (fun a => av (f a)) = av (fun b => av (fun a => f a b)) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  simp only [av_eq]
  rw [expect_comm]

open Classical in
/-- Real-valued indicator. -/
def yes (p : Prop) : ℝ := if p then 1 else 0

@[simp] lemma yes_true : yes True = 1 := by simp [yes]
@[simp] lemma yes_false : yes False = 0 := by simp [yes]

lemma av_restrict (p : A → Prop) (f : A → ℝ) :
    av (fun a => yes (p a) * f a) =
    (Nat.card {a // p a} : ℝ) / Nat.card A * av (fun a : {a // p a} => f a) := by
  classical
  let := Fintype.ofFinite A
  rw [av_eq, av_eq, div_mul_eq_mul_div, Nat.card_eq_fintype_card, Fintype.card_mul_expect]
  simp [expect_eq_sum_div_card, yes, Nat.card_eq_fintype_card]

  rw [← sum_filter, sum_subtype _ (p := p) (by simp)]

lemma av_yes (p : A → Prop) :
    av (fun a => yes (p a)) = (Nat.card {a // p a} : ℝ) / Nat.card A := by
  rcases isEmpty_or_nonempty {a // p a} with h|h
  · simpa using av_restrict p (fun _ => 1)
  · simpa using av_restrict p (fun _ => 1)

lemma av_hit (a : A) :
    av (fun x => yes (x = a)) = (Nat.card A : ℝ)⁻¹ := by
  rw [av_yes]
  simp

/-- `mix t r s` goes from value `r` to value `s`, with parameter `t`. -/
def mix (t r s : ℝ) := (1 - t) * r + t * s

lemma av_mix [Nonempty A] (p : A → Prop) (t : ℝ) (ht : av (fun x => yes (p x)) = t)
    (f : A → ℝ) (r s : ℝ) (hr : ∀ x, ¬p x → f x = r) (hs : ∀ x, p x → f x = s) :
    av f = mix t r s := by
  calc
    _ = av (fun x => r + yes (p x) * (s-r)) := by
      refine av_congr fun x => ?_
      by_cases h : p x
      · simp [h, hs x h]
      · simp [h, hr x h]
    _ = _ := by
      rw [av_add, av_const, av_mul, ht, mix]
      ring

variable [Nonempty A]

/-- Equiprobable fibers by symmetry. -/
def Balanced (p : A → B) : Prop :=
  ∀ y z, ∃ e : A ≃ A, ∀ a, p a = y ↔ p (e a) = z

namespace Balanced
variable {p : A → B}

omit [Finite A] [Finite B] in
lemma inhab (h : Balanced p) (y : B) : Nonempty {a // p a = y} := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨e,he⟩ := h (p a) y
  exact ⟨⟨_, (he a).mp rfl⟩⟩

/-- Condition on `p`. -/
lemma av_fiber (h : Balanced p) (f : A → ℝ) :
    av f = av (fun y => av (fun a : {a // p a = y} => f a)) := by
  obtain ⟨x⟩ := ‹Nonempty A›
  choose e he using fun y => h y (p x)
  let K (y : B) := {a // p a = y}
  let E (y : B) : K y ≃ K (p x) := (e y).subtypeEquiv (he y)
  let D : (B × K (p x)) ≃ A :=
    (Equiv.sigmaEquivProdOfEquiv E).symm.trans (Equiv.sigmaFiberEquiv p)
  rw [← av_comp D, av_prod]
  refine av_congr fun y => av_equiv (E y).symm (fun _ => ?_)
  rfl

lemma through (h : Balanced p) (f : B → ℝ) : av (fun a => f (p a)) = av f := by
  rw [h.av_fiber]
  refine av_congr fun y => ?_
  have := h.inhab y
  exact (av_congr fun a => congrArg f a.prop).trans (av_const (A := {a // p a = y}) _)

lemma hit (h : Balanced p) (y : B) :
    av (fun a => yes (p a = y)) = (Nat.card B : ℝ)⁻¹ :=
  (h.through fun z => yes (z = y)).trans (av_hit y)

omit [Finite A] [Finite B] [Nonempty A] in
lemma by_shift [AddGroup B] (h : ∀ b : B, ∃ e : A ≃ A, ∀ a, p (e a) = b + p a) :
    Balanced p := by
  intro y z
  obtain ⟨e, he⟩ := h (z-y)
  refine ⟨e, fun a => ?_⟩
  rw [he]
  exact (add_right_inj (z-y)).symm.trans (by rw [sub_add_cancel])

end Balanced

scoped instance finiteLin {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [Finite M] [Finite N] :
    Finite (M →ₗ[R] N) := Finite.of_injective _ DFunLike.coe_injective

/-!
### Two operators for the symplectic fixed-space count

For expectations of a test function `f` of the fixed-space dimension `d`,
`bias` weights by the number of nonzero fixed vectors; `branch` is for
the stabilizer of one vector (explained in the count below).
-/

def bias (f : ℕ → ℝ) (d : ℕ) := ((q : ℝ)^d - 1) * f d

def branch (f : ℕ → ℝ) (d : ℕ) :=
  mix (((q : ℝ)^d)⁻¹) (f d) (mix (q : ℝ)⁻¹ (f (d+1)) (f (d+2)))

lemma via_bias (f : ℕ → ℝ) : ∃ k : ℝ, ∃ h : ℕ → ℝ, f = fun d => k + bias q h d := by
  refine ⟨f 0, fun d => (f d - f 0)/((q : ℝ)^d - 1), ?_⟩
  ext d
  simp only [bias]
  by_cases hd : d = 0
  · simp [hd]
  · have hn : (q : ℝ)^d - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ (q1 q) hd).ne'
    rw [mul_div_cancel₀ _ hn]
    ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine
