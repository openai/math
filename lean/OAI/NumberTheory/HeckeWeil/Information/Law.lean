module
public import OAI.NumberTheory.HeckeWeil.Information.Basic

/-!
# Mass identities and uniform maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Information
open Finset Real
open scoped BigOperators Classical

variable {A B α β : Type*}

section
variable [Fintype A]

lemma expect_prod [Fintype B] (f : A × B → ℝ) :
    𝔼 x, f x = 𝔼 a, 𝔼 b, f (a, b) := by simpa using expect_product univ univ f

lemma expect_equiv [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    𝔼 a, f (e a) = 𝔼 b, f b := Fintype.expect_equiv e _ _ (fun _ => rfl)

lemma expect_mass (f : A → α) (i : α) [DecidablePred (fun a => f a = i)] :
    (𝔼 a, if f a = i then (1 : ℝ) else 0) = mass f i := (prob_eq_expect _).symm

lemma mass_eq_expect (f : A → α) (i : α) [DecidablePred (fun a => f a = i)] :
    mass f i = 𝔼 a, if f a = i then (1 : ℝ) else 0 := prob_eq_expect _

lemma expect_of_mass (f : A → α) (g : α → ℝ) {s : Finset α} (hs : ∀ a, f a ∈ s) :
    (𝔼 a, g (f a)) = ∑ i ∈ s, mass f i * g i := by
  simp_rw [mass_eq_expect, expect_mul]
  rw [← expect_sum_comm]
  simp [ite_mul, hs]

lemma expect_range (f : A → α) (g : α → ℝ) :
    (𝔼 a, g (f a)) = ∑ i ∈ (Set.finite_range f).toFinset, mass f i * g i :=
  expect_of_mass f g (by simp)

end

section
variable [Finite A]

lemma mass_zero_of_notMem {f : A → α} {i : α} (h : i ∉ Set.range f) :
    mass f i = 0 := by
  let := Fintype.ofFinite A
  have : ∀ a, f a ≠ i := fun a ha => h ⟨a, ha⟩
  simp [mass_eq_expect, this]

lemma sum_mass_of [Nonempty A] (f : A → α) {s : Finset α} (hs : ∀ a, f a ∈ s) :
    ∑ i ∈ s, mass f i = 1 := by
  let := Fintype.ofFinite A
  simpa using (expect_of_mass f (fun _ => 1) hs).symm

lemma sum_mass [Nonempty A] [Fintype α] (f : A → α) : ∑ i, mass f i = 1 :=
  sum_mass_of f (fun _ => mem_univ _)

lemma sum_mass_le (f : A → α) (s : Finset α) : ∑ i ∈ s, mass f i ≤ 1 := by
  cases isEmpty_or_nonempty A
  · simp [mass, prob]
  · rw [← sum_mass_of f (s := s ∪ (Set.finite_range f).toFinset) (by simp)]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left
      (fun _ _ _ => mass_nonneg _ _)

lemma prob_or (p q : A → Prop) :
    prob (fun a => p a ∨ q a) ≤ prob p + prob q := by
  let := Fintype.ofFinite A
  simp only [prob_eq_expect, ← expect_add_distrib]
  refine expect_le_expect fun a _ => ?_
  by_cases hp : p a <;> by_cases hq : q a <;> norm_num [hp, hq]

lemma prob_not [Nonempty A] (p : A → Prop) :
    prob (fun a => ¬ p a) = 1 - prob p := by
  let := Fintype.ofFinite A
  rw [prob_eq_expect, prob_eq_expect, eq_sub_iff_add_eq, ← expect_add_distrib]
  exact (expect_congr rfl (g := fun _ => 1) (fun a _ => by by_cases h : p a <;> simp [h]))
    |>.trans (Fintype.expect_const _)

lemma prob_exists {ι : Type*} [Fintype ι] (p : ι → A → Prop) :
    prob (fun a => ∃ i, p i a) ≤ ∑ i, prob (p i) := by
  let := Fintype.ofFinite A
  simp only [prob_eq_expect]
  rw [← expect_sum_comm]
  refine expect_le_expect fun a _ => ?_
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    simpa only [ite_eq_left hi] using (single_le_sum (f := fun i => if p i a then (1 : ℝ) else 0)
      (by intros; split <;> norm_num) (mem_univ i))
  · exact sum_nonneg fun i _ => by split <;> norm_num

lemma prob_prod [Finite B] (p : A → Prop) (q : B → Prop) :
    prob (fun x : A × B => p x.1 ∧ q x.2) = prob p * prob q := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  simp only [prob_eq_expect, expect_prod]
  rw [expect_mul]
  refine expect_congr rfl fun a _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun b _ => ?_
  by_cases hp : p a <;> simp [hp]

lemma mass_prod [Finite B] (f : A → α) (g : B → β) (x : α × β) :
    mass (fun y : A × B => (f y.1, g y.2)) x = mass f x.1 * mass g x.2 := by
  simp only [mass, Prod.ext_iff]
  exact prob_prod (fun a => f a = x.1) (fun b => g b = x.2)

end

/-! ## Uniform -/

section
variable [Finite A] [Nonempty A] [Finite α]

lemma uniform_iff_mass {f : A → α} :
    Uniform f ↔ ∀ i : α, mass f i = (Nat.card α : ℝ)⁻¹ := by
  have : Nonempty α := Nonempty.map f inferInstance
  refine forall_congr' fun i => ?_
  have ha : (Nat.card A : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hc : (Nat.card α : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [mass, prob, ← one_div, div_eq_div_iff ha hc, one_mul]
  norm_cast

lemma Uniform.mass_eq {f : A → α} (h : Uniform f) (i : α) :
    mass f i = (Nat.card α : ℝ)⁻¹ := uniform_iff_mass.mp h i

lemma Uniform.prod [Finite B] [Nonempty B] [Finite β] {f : A → α} {g : B → β}
    (hf : Uniform f) (hg : Uniform g) :
    Uniform (fun x : A × B => (f x.1, g x.2)) := by
  rw [uniform_iff_mass]
  intro i
  rw [mass_prod, hf.mass_eq, hg.mass_eq, Nat.card_prod, Nat.cast_mul, mul_inv]

end

lemma mass_id (A : Type*) (i : A) : mass (fun a : A => a) i = (Nat.card A : ℝ)⁻¹ := by
  simp [mass, prob]

lemma Uniform.expect [Fintype A] [Nonempty A] [Fintype α]
    {f : A → α} (h : Uniform f) (g : α → ℝ) :
    (𝔼 a, g (f a)) = 𝔼 i, g i := by
  rw [expect_of_mass f g (fun _ => mem_univ _), Fintype.expect_eq_sum_div_card]
  simp_rw [h.mass_eq]
  rw [← mul_sum, Nat.card_eq_fintype_card, inv_mul_eq_div]

lemma uniform_iff_expect [Fintype A] [Nonempty A] [Fintype α] {f : A → α} :
    Uniform f ↔ ∀ g : α → ℝ, (𝔼 a, g (f a)) = 𝔼 i, g i := by
  refine ⟨Uniform.expect, fun h => uniform_iff_mass.mpr fun i => ?_⟩
  rw [← mass_id α i, mass_eq_expect, mass_eq_expect]
  exact h (fun j => if j = i then 1 else 0)

lemma uniform_id (A : Type*) : Uniform (fun a : A => a) := by intro; simp

lemma uniform_equiv (e : A ≃ α) : Uniform (fun a => e a) := by
  intro i
  let : Unique {a // e a = i} :=
    ⟨⟨⟨e.symm i, by simp⟩⟩, fun ⟨a, h⟩ => Subtype.ext (e.injective (by simpa using h))⟩
  rw [Nat.card_congr e, Nat.card_unique, one_mul]

lemma Uniform.finite [Finite A] [Nonempty A] {f : A → α} (h : Uniform f) : Finite α := by
  by_contra hc
  have : Infinite α := not_finite_iff_infinite.mp hc
  exact (Nat.card_pos (α := A)).ne (by simpa using h (Classical.ofNonempty))

lemma Uniform.nonempty [Nonempty A] {f : A → α} (_h : Uniform f) : Nonempty α :=
  Nonempty.map f inferInstance

lemma Uniform.surjective [Finite A] [Nonempty A] {f : A → α} (h : Uniform f) :
    Function.Surjective f := by
  intro i
  have : 0 < Nat.card {a // f a = i} :=
    pos_of_mul_pos_left ((h i).symm ▸ Nat.card_pos) (Nat.zero_le (Nat.card α))
  obtain ⟨⟨a, h⟩⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨a, h⟩

section
variable [Finite A] [Nonempty A] {f : A → α}

lemma Uniform.prob_comp (h : Uniform f) (p : α → Prop) :
    prob (fun a => p (f a)) = prob p := by
  have := h.finite
  let := Fintype.ofFinite A
  let := Fintype.ofFinite α
  rw [prob_eq_expect, prob_eq_expect]
  exact h.expect (fun i => if p i then 1 else 0)

lemma Uniform.mass_comp (h : Uniform f) (g : α → β) (i : β) :
    mass (fun a => g (f a)) i = mass g i := h.prob_comp (fun a => g a = i)

lemma Uniform.comp {g : α → β} (hg : Uniform g) (hf : Uniform f) :
    Uniform (fun a => g (f a)) := by
  have := hf.finite
  have := hf.nonempty
  have := hg.finite
  exact uniform_iff_mass.mpr fun i => (hf.mass_comp g i).trans (hg.mass_eq i)

lemma Uniform.of_comp {g : α → β} (hg : Uniform (fun a => g (f a))) (hf : Uniform f) :
    Uniform g := by
  have := hf.finite
  have := hf.nonempty
  have := hg.finite
  exact uniform_iff_mass.mpr fun i => (hf.mass_comp g i).symm.trans (hg.mass_eq i)

lemma Uniform.preimage_iff (h : Uniform f) (g : α → β) :
    Uniform (fun a => g (f a)) ↔ Uniform g :=
  ⟨fun h' => h'.of_comp h, fun h' => h'.comp h⟩

/-- Uniform input change preserves entropy. -/
lemma Uniform.info_comp (h : Uniform f) (g : α → β) :
    info (fun a => g (f a)) = info g := by
  have := h.finite
  let := Fintype.ofFinite A
  let := Fintype.ofFinite α
  rw [info_eq_expect, info_eq_expect]
  simp_rw [h.mass_comp g]
  exact h.expect (fun a => -log (mass g (g a)))

lemma Uniform.info_eq (h : Uniform f) : info f = log (Nat.card α) := by
  have := h.finite
  let := Fintype.ofFinite A
  simp [info_eq_expect, h.mass_eq]

end

lemma uniform_fst (A B : Type*) : Uniform (fun x : A × B => x.1) := by
  intro i
  let e : {x : A × B // x.1 = i} ≃ B :=
    ⟨fun x => x.1.2, fun y => ⟨(i, y), rfl⟩, fun x => by simp [← x.2], fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, mul_comm]

lemma uniform_snd (A B : Type*) : Uniform (fun x : A × B => x.2) := by
  intro i
  let e : {x : A × B // x.2 = i} ≃ A :=
    ⟨fun x => x.1.1, fun y => ⟨(y, i), rfl⟩, fun x => by simp [← x.2], fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod]

section
variable [Finite A] [Nonempty A] [Finite B] [Nonempty B]

/-- Uniform triangular construction. -/
lemma Uniform.pair {f : A → α} (hf : Uniform f) (g : A → B → β)
    (hg : ∀ a, Uniform (g a)) :
    Uniform (fun x : A × B => (f x.1, g x.1 x.2)) := by
  have := hf.finite
  have := (hg Classical.ofNonempty).finite
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  refine uniform_iff_expect.mpr fun w => ?_
  rw [expect_prod, expect_prod, ← hf.expect (fun i => 𝔼 j, w (i, j))]
  exact expect_congr rfl fun a _ => (hg a).expect (fun j => w (f a, j))

lemma uniform_of_right (f : A × B → α) (h : ∀ a, Uniform (fun b => f (a, b))) :
    Uniform f :=
  (uniform_snd A α).comp ((uniform_id A).pair (fun a b => f (a, b)) h)

lemma uniform_of_left (f : A × B → α) (h : ∀ b, Uniform (fun a => f (a, b))) :
    Uniform f := by
  exact Uniform.comp (f := fun x : A × B => (x.2, x.1))
    (uniform_of_right (fun x : B × A => f (x.2, x.1)) h)
    (uniform_equiv (Equiv.prodComm A B))

end

/-! ## Joint coordinate chart -/

/-- Size ratio (rounded down, at least one). -/
def slackSize (A α : Type*) := max (Nat.card A / Nat.card α) 1

instance : NeZero (slackSize A α) := ⟨by unfold slackSize; omega⟩

/-- Standard alphabet for size ratio. -/
abbrev Slack (A α : Type*) := Fin (slackSize A α)

namespace Uniform
variable [Finite A] [Nonempty A] {f : A → α} (h : Uniform f)
include h

lemma card_fiber (i : α) : Nat.card {a // f a = i} = slackSize A α := by
  have := h.finite
  have := h.nonempty
  have hne : Nonempty {a // f a = i} := by
    obtain ⟨a, ha⟩ := h.surjective i; exact ⟨⟨a, ha⟩⟩
  rw [slackSize, ← h i, Nat.mul_div_cancel _ Nat.card_pos, max_eq_left]
  exact Nat.card_pos

/-- Coordinate for each fiber. -/
def fiberChart (i : α) : {a // f a = i} ≃ Slack A α :=
  Finite.equivFinOfCardEq (h.card_fiber i)

/-- Split a source into a uniform coordinate and a complementary label. -/
def chart : A ≃ α × Slack A α :=
  (Equiv.sigmaFiberEquiv f).symm.trans <|
    (Equiv.sigmaCongrRight h.fiberChart).trans (Equiv.sigmaEquivProd _ _)

@[simp] lemma chart_fst (x : A) : (h.chart x).1 = f x := rfl

lemma apply_chart_symm (x : α × Slack A α) : f (h.chart.symm x) = x.1 := by
  rw [← h.chart_fst, Equiv.apply_symm_apply]

end Uniform

end OAI.NumberTheory.HeckeWeil.Information
