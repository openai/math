module
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Uniform finite average and probability -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad





namespace Info
open scoped BigOperators
open Finset

variable {X Y A B : Type*}

/-- Average on uniform finite space (ignores Fintype). -/
def avg (f : X → ℝ) : ℝ := (∑' x, f x) / Nat.card X

/-- Cost indicator of a predicate. -/
def tick (p : Prop) : ℝ := by classical exact if p then 1 else 0

/-- Probability on uniform finite space. -/
def prob (p : X → Prop) := avg fun x => tick (p x)


section Average

theorem avg_eq_expect [Fintype X] (f : X → ℝ) : avg f = 𝔼 x, f x := by
  simp [avg, Nat.card_eq_fintype_card, tsum_fintype, expect_eq_sum_div_card]

theorem avg_relabel (e : X ≃ Y) (f : Y → ℝ) : avg (fun x => f (e x)) = avg f := by
  rw [avg, avg, e.tsum_eq f, Nat.card_congr e]

theorem avg_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : avg f = avg g :=
  congrArg avg (funext h)

variable [Finite X] [Finite Y]

@[simp] theorem avg_const [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  cases nonempty_fintype X
  rw [avg_eq_expect, expect_const univ_nonempty]

omit [Finite X] in
@[simp] theorem avg_zero : avg (fun _ : X => (0 : ℝ)) = 0 := by simp [avg]

theorem avg_add (f g : X → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  cases nonempty_fintype X
  simp [avg_eq_expect, expect_add_distrib]

theorem avg_sub (f g : X → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  cases nonempty_fintype X
  simp [avg_eq_expect, expect_sub_distrib]

theorem avg_neg (f : X → ℝ) : avg (fun x => -f x) = -avg f := by
  simpa using avg_sub (fun _ => 0) f

theorem avg_mul (c : ℝ) (f : X → ℝ) : avg (fun x => c * f x) = c * avg f := by
  cases nonempty_fintype X
  simp [avg_eq_expect, ← mul_expect]


theorem avg_mul_right (f : X → ℝ) (c : ℝ) : avg (fun x => f x * c) = avg f * c := by
  simp_rw [mul_comm _ c]
  rw [avg_mul]

theorem avg_div (f : X → ℝ) (c : ℝ) : avg (fun x => f x / c) = avg f / c :=
  by simp_rw [div_eq_mul_inv, avg_mul_right]

theorem avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  cases nonempty_fintype X
  rw [avg_eq_expect, avg_eq_expect]
  exact expect_le_expect (fun _ _ => h _)

theorem avg_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  avg_zero.symm.le.trans (avg_mono h)

theorem avg_le [Nonempty X] {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : avg f ≤ c :=
  (avg_mono h).trans_eq (avg_const c)

theorem avg_pos {f : X → ℝ} (h : ∀ x, 0 ≤ f x) (h' : ∃ x, 0 < f x) : 0 < avg f := by
  obtain ⟨x, hx⟩ := h'
  let : Nonempty X := ⟨x⟩
  cases nonempty_fintype X
  rw [avg_eq_expect, expect_eq_sum_div_card]
  exact div_pos (sum_pos' (fun _ _ => h _) ⟨x, mem_univ _, hx⟩) (by simp; positivity)

theorem avg_sum (s : Finset A) (f : X → A → ℝ) :
    avg (fun x => ∑ a ∈ s, f x a) = ∑ a ∈ s, avg (fun x => f x a) := by
  cases nonempty_fintype X
  simp [avg_eq_expect, expect_sum_comm]


theorem avg_comm (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  cases nonempty_fintype X
  cases nonempty_fintype Y
  simp_rw [avg_eq_expect]
  rw [expect_comm]

theorem avg_prod (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  cases nonempty_fintype X
  cases nonempty_fintype Y
  simp_rw [avg_eq_expect]
  simpa using expect_product univ univ f

theorem avg_prod_mul (f : X → ℝ) (g : Y → ℝ) :
    avg (fun z : X × Y => f z.1 * g z.2) = avg f * avg g := by
  rw [avg_prod]
  simp_rw [avg_mul, avg_mul_right]

theorem avg_fst [Nonempty Y] (f : X → ℝ) :
    avg (fun z : X × Y => f z.1) = avg f := by
  rw [avg_prod]
  simp

theorem avg_snd [Nonempty X] (f : Y → ℝ) :
    avg (fun z : X × Y => f z.2) = avg f := by
  rw [avg_prod]
  simp

end Average

section Tick

variable (p q : Prop)

theorem tick_eq [Decidable p] : tick p = if p then 1 else 0 := by
  by_cases h : p <;> simp [tick, h]

@[simp] theorem tick_true : tick True = 1 := by simp [tick]

@[simp] theorem tick_false : tick False = 0 := by simp [tick]

theorem tick_nonneg : 0 ≤ tick p := by by_cases p <;> simp [*]

theorem tick_le_one : tick p ≤ 1 := by by_cases p <;> simp [*]

theorem tick_and : tick (p ∧ q) = tick p * tick q := by by_cases p <;> simp [*]


theorem tick_not : tick (¬p) = 1 - tick p := by by_cases p <;> simp [*]

theorem tick_mono {p q : Prop} (h : p → q) : tick p ≤ tick q :=
  by
    by_cases hp : p
    · simp [hp, h hp]
    · simpa [hp] using tick_nonneg q

theorem tick_mul_eq [Decidable p] (r : ℝ) : tick p * r = if p then r else 0 :=
  by by_cases p <;> simp [*]

theorem tick_mul_congr {p : Prop} {r s : ℝ} (h : p → r = s) : tick p * r = tick p * s := by
  by_cases hp : p
  · rw [h hp]
  · simp [hp]

theorem tick_mul_mono {p : Prop} {r s : ℝ} (h : p → r ≤ s) : tick p * r ≤ tick p * s := by
  by_cases hp : p
  · simpa [hp] using h hp
  · simp [hp]

end Tick

section Probability

variable (p : X → Prop)

theorem prob_congr {p q : X → Prop} (h : ∀ x, p x ↔ q x) : prob p = prob q :=
  congrArg prob (funext fun x => propext (h x))

theorem prob_relabel (e : X ≃ Y) (q : Y → Prop) : prob (fun x => q (e x)) = prob q :=
  avg_relabel e (fun y => tick (q y))

theorem prob_eq_card [Finite X] : prob p = (Nat.card { x // p x } : ℝ) / Nat.card X := by
  classical
  cases nonempty_fintype X
  simp [prob, avg, tick_eq, Nat.card_eq_fintype_card, Fintype.card_subtype, tsum_fintype]

theorem prob_eq_filter [Fintype X] [DecidablePred p] :
    prob p = (#{ x | p x } : ℝ) / Fintype.card X := by
  simp [prob_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

@[simp] theorem prob_false : prob (fun _ : X => False) = 0 := by simp [prob]

variable [Finite X] [Finite Y]

theorem prob_nonneg : 0 ≤ prob p := avg_nonneg fun _ => tick_nonneg _

theorem prob_pos {p : X → Prop} (h : ∃ x, p x) : 0 < prob p := by
  obtain ⟨x,hx⟩ := h
  exact avg_pos (fun x => tick_nonneg (p x)) ⟨x, by simp [hx]⟩

theorem prob_mono {p q : X → Prop} (h : ∀ x, p x → q x) : prob p ≤ prob q :=
  avg_mono fun x => tick_mono (h x)

theorem prob_single (x : X) : prob (· = x) = (Nat.card X : ℝ)⁻¹ := by
  classical
  cases nonempty_fintype X
  simp [prob, avg, tick_eq, tsum_fintype]

theorem prob_or_le (q : X → Prop) : prob (fun x => p x ∨ q x) ≤ prob p + prob q := by
  unfold prob
  rw [← avg_add]
  refine avg_mono fun x => ?_
  by_cases p x <;> by_cases q x <;> simp [*]

theorem prob_exists_mem_le (s : Finset A) (q : A → X → Prop) :
    prob (fun x => ∃ a ∈ s, q a x) ≤ ∑ a ∈ s, prob (q a) := by
  unfold prob
  rw [← avg_sum _ (fun x a => tick (q a x))]
  refine avg_mono fun x => ?_
  by_cases h : ∃ a ∈ s, q a x
  · obtain ⟨a, ha, hx⟩ := h
    exact (tick_mono (fun _ => hx)).trans (single_le_sum (fun b _ => tick_nonneg (q b x)) ha)
  · simpa [h] using sum_nonneg (fun a (_ : a ∈ s) => tick_nonneg (q a x))


theorem prob_exists_le [Fintype A] (q : A → X → Prop) :
    prob (fun x => ∃ a, q a x) ≤ ∑ a, prob (q a) := by
  simpa using prob_exists_mem_le univ q

theorem prob_prod (q : Y → Prop) :
    prob (fun z : X × Y => p z.1 ∧ q z.2) = prob p * prob q := by
  unfold prob
  rw [← avg_prod_mul]
  simp_rw [tick_and]

theorem prob_fst [Nonempty Y] : prob (fun z : X × Y => p z.1) = prob p :=
  avg_fst (fun x => tick (p x))

theorem avg_tick_not (f : X → ℝ) :
    avg (fun x => tick (¬p x) * f x) = avg f - avg (fun x => tick (p x) * f x) := by
  simp_rw [tick_not, sub_mul, one_mul, avg_sub]

theorem avg_tick_const (r : ℝ) :
    avg (fun x => tick (p x) * r) = prob p * r := avg_mul_right _ r

theorem markov {f : X → ℝ} (h : ∀ x, 0 ≤ f x) {r : ℝ} (hr : 0 < r) :
    prob (fun x => r ≤ f x) ≤ avg f / r := by
  rw [le_div_iff₀ hr, ← avg_tick_const]
  refine avg_mono fun x => ?_
  rw [tick_mul_eq]
  split
  · assumption
  · exact h x

variable [Nonempty X]

theorem prob_snd (q : Y → Prop) : prob (fun z : X × Y => q z.2) = prob q :=
  avg_snd (fun y => tick (q y))

@[simp] theorem prob_true : prob (fun _ : X => True) = 1 := by simp [prob]


theorem prob_le_one : prob p ≤ 1 := avg_le fun _ => tick_le_one _

theorem prob_not : prob (fun x => ¬p x) = 1 - prob p := by
  unfold prob
  simp_rw [tick_not, avg_sub, avg_const]

end Probability

section Distribution

/-- Mass function at a label of a variable. -/
def mass (f : X → A) (a : A) := prob fun x => f x = a

variable [Finite X] (f : X → A)

theorem mass_nonneg (a : A) : 0 ≤ mass f a := prob_nonneg _

theorem mass_pos (x : X) : 0 < mass f (f x) := prob_pos ⟨x,rfl⟩

theorem sum_mass (s : Finset A) :
    ∑ a ∈ s, mass f a = prob (fun x => f x ∈ s) := by
  classical
  unfold mass prob
  rw [← avg_sum s (fun x a => tick (f x = a))]
  refine avg_congr fun x => ?_
  simp [tick_eq]

theorem sum_mass_le [Nonempty X] (s : Finset A) :
    ∑ a ∈ s, mass f a ≤ 1 := by
  rw [sum_mass]
  exact prob_le_one _

theorem mass_le_one [Nonempty X] (a : A) : mass f a ≤ 1 := prob_le_one _

theorem avg_eq_mass {s : Finset A} (hs : ∀ x, f x ∈ s) (c : A → ℝ) :
    avg (fun x => c (f x)) = ∑ a ∈ s, mass f a * c a := by
  classical
  unfold mass prob
  simp_rw [← avg_mul_right]
  rw [← avg_sum s (fun x a => tick (f x = a) * c a)]
  exact avg_congr fun x => by simp [tick_mul_eq, hs]

theorem avg_eq_mass_all [Fintype A] (c : A → ℝ) :
    avg (fun x => c (f x)) = ∑ a, mass f a * c a :=
  avg_eq_mass f (fun _ => mem_univ _) c

end Distribution

/-- Pair variables. -/
def both (f : X → A) (g : X → B) : X → A × B := fun x => (f x, g x)

@[simp] theorem both_apply (f : X → A) (g : X → B) (x : X) : both f g x = (f x, g x) := rfl

/-- Conditional mass f-given-g, row index first (condition g), column f. -/
def likelihood (f : X → A) (g : X → B) (b : B) (a : A) :=
  mass (both f g) (a,b) / mass g b

section Likelihood

variable [Finite X] (f : X → A) (g : X → B)

theorem joint_mass_le (a : A) (b : B) : mass (both f g) (a,b) ≤ mass g b :=
  prob_mono fun _ h => congrArg Prod.snd h

theorem likelihood_nonneg (b : B) (a : A) : 0 ≤ likelihood f g b a :=
  div_nonneg (mass_nonneg _ _) (mass_nonneg _ _)

theorem likelihood_pos (x : X) : 0 < likelihood f g (g x) (f x) :=
  div_pos (mass_pos (both f g) x) (mass_pos _ _)

theorem likelihood_le_one (b : B) (a : A) : likelihood f g b a ≤ 1 :=
  div_le_one_of_le₀ (joint_mass_le _ _ _ _) (mass_nonneg _ _)

theorem joint_mass_eq (a : A) (b : B) :
    mass (both f g) (a,b) = mass g b * likelihood f g b a := by
  rcases (mass_nonneg g b).eq_or_lt with he|he

  · rw [← he, zero_mul]
    exact le_antisymm ((joint_mass_le f g a b).trans_eq he.symm) (mass_nonneg _ _)
  · rw [likelihood, mul_div_cancel₀ _ he.ne']

theorem sum_likelihood_le (s : Finset A) (b : B) :
    ∑ a ∈ s, likelihood f g b a ≤ 1 := by
  classical
  simp_rw [likelihood, div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  refine div_le_one_of_le₀ ?_ (mass_nonneg _ _)
  have e := sum_mass (both f g) (s ×ˢ {b})
  rw [sum_product] at e
  simp only [sum_singleton, both_apply, mem_product, mem_singleton] at e
  rw [e]
  exact prob_mono fun _ h => h.2

theorem avg_likelihood {s : Finset A} (hs : ∀ x, f x ∈ s) (c : B → A → ℝ) :
    avg (fun x => c (g x) (f x))
      = avg (fun x => ∑ a ∈ s, likelihood f g (g x) a * c (g x) a) := by
  classical
  let t := (Set.finite_range g).toFinset
  have ht (x : X) : g x ∈ t := by simp [t]
  have hst (x : X) : both f g x ∈ s ×ˢ t := mem_product.mpr ⟨hs x, ht x⟩
  refine (avg_eq_mass (both f g) hst (fun p => c p.2 p.1)).trans ?_
  rw [avg_eq_mass g ht (fun b => ∑ a ∈ s, likelihood f g b a * c b a), sum_product, sum_comm]
  simp_rw [joint_mass_eq, mul_assoc, mul_sum]

end Likelihood

/-- f distinguishes any points distinguished by g. -/
def Determines (f : X → A) (g : X → B) : Prop :=
  ∀ ⦃x y⦄, f x = f y → g x = g y

namespace Determines

variable {C : Type*} {f : X → A} {g : X → B} {h : X → C}

@[refl] theorem refl (f : X → A) : Determines f f := fun _ _ => id

theorem trans (h₁ : Determines f g) (h₂ : Determines g h) : Determines f h :=
  fun _ _ e => h₂ (h₁ e)

theorem pair (h₁ : Determines f g) (h₂ : Determines f h) : Determines f (both g h) :=
  fun _ _ e => Prod.ext (h₁ e) (h₂ e)

theorem left : Determines (both f g) f := fun _ _ => congrArg Prod.fst

theorem right : Determines (both f g) g := fun _ _ => congrArg Prod.snd

theorem injective (hf : Function.Injective f) (g : X → B) : Determines f g :=
  fun _ _ e => congrArg g (hf e)

theorem comp (f : X → A) (k : A → B) : Determines f (fun x => k (f x)) :=
  fun _ _ => congrArg k

theorem pre (h : Determines f g) (e : Y → X) :
    Determines (fun y => f (e y)) (fun y => g (e y)) :=
  fun _ _ e => h e

theorem decode [Nonempty X] (h : Determines f g) : ∃ k : A → B, ∀ x, k (f x) = g x :=
  ⟨fun a => g (Function.invFun f a), fun _ => h (Function.invFun_eq ⟨_, rfl⟩)⟩

end Determines
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info
