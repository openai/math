module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Compact
public import OAI.NumberTheory.HeckeWeil.Money

/-!
# Counting to get graphs

For the expander estimates of `Radix/Expand.lean`, we want
uniform probability in elementary form, with a union bound and iid sampling.
Everything is formulated with masks (= Prop-arrays, as used for the
routing algorithms). Also prove the small support count estimate here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {I J Ω : Type}

lemma pop_univ [Finite I] : pop (fun _ : I => True) = Nat.card I := by
  let := Fintype.ofFinite I; simp [pop_eq, Nat.card_eq_fintype_card]

lemma pop_mono [Finite I] {a b : I → Prop} (h : a ≤ b) : pop a ≤ pop b :=
  Nat.card_le_card_of_injective (fun i : {i // a i} => (⟨i, h i i.2⟩ : {i // b i}))
    (by intro i j eq; exact Subtype.ext (congrArg (fun x : Subtype b => x.val) eq))

lemma pop_prod [Finite I] [Finite J] (a : I → Prop) (b : J → Prop) :
    pop (fun ij : I × J => a ij.1 ∧ b ij.2) = pop a * pop b := by
  unfold pop
  rw [← Nat.card_prod]
  exact Nat.card_congr
    ⟨fun ij => (⟨ij.1.1, ij.2.1⟩, ⟨ij.1.2, ij.2.2⟩),
      fun ij => ⟨(ij.1, ij.2), ij.1.2, ij.2.2⟩, fun _ => rfl, fun _ => rfl⟩

lemma pop_lift [Finite I] [Finite J] (a : I → Prop) :
    pop (fun ij : I × J => a ij.1) = pop a * Nat.card J := by
  simpa [pop_univ] using pop_prod a (fun _ : J => True)

lemma pop_sdiff_add [Finite I] {p q : I → Prop} (h : q ≤ p) :
    pop (fun i => p i ∧ ¬ q i) + pop q = pop p := by
  let := Fintype.ofFinite I
  rw [pop_eq, pop_eq, pop_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : q i
  · simp [e, h _ e]
  · simp [e]

lemma pop_zero [Finite I] {p : I → Prop} : pop p = 0 ↔ ∀ i, ¬ p i := by
  let := Fintype.ofFinite I
  rw [pop_eq, Finset.sum_eq_zero_iff_of_nonneg (by intros; omega)]
  simp

lemma pop_ex [Finite Ω] [Fintype I] (p : I → Ω → Prop) :
    pop (fun ω => ∃ i, p i ω) ≤ ∑ i, pop (p i) := by
  let := Fintype.ofFinite Ω
  simp only [pop_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ∃ i, p i ω
  · simp only [ite_eq_left h]
    obtain ⟨i, hi⟩ := h
    exact le_trans (by simp [hi]) (Finset.single_le_sum (by intros; omega) (Finset.mem_univ i))
  · simp [h]

lemma pop_lt [Finite Ω] {p : Ω → Prop} (h : pop p < Nat.card Ω) : ∃ ω, ¬ p ω := by
  by_contra! all
  refine (not_le_of_gt h) ?_
  rw [← pop_univ]
  exact pop_mono fun i _ => all i

/-- Density. For probability use nonempty finite `Ω`. -/
def prob (p : Ω → Prop) : ℝ := pop p / (Nat.card Ω : ℝ)

lemma prob_mono [Finite Ω] {p q : Ω → Prop} (h : p ≤ q) : prob p ≤ prob q := by
  unfold prob; gcongr; exact pop_mono h

lemma prob_lt [Finite Ω] [Nonempty Ω] {p : Ω → Prop} (h : prob p < 1) : ∃ ω, ¬ p ω := by
  unfold prob at h
  rw [div_lt_one (by exact_mod_cast Nat.card_pos)] at h
  apply pop_lt; exact_mod_cast h

/-- Union bound. -/
lemma prob_ex [Finite Ω] [Fintype I] (p : I → Ω → Prop) :
    prob (fun ω => ∃ i, p i ω) ≤ ∑ i, prob (p i) := by
  unfold prob
  rw [← Finset.sum_div, ← Nat.cast_sum]
  gcongr
  exact pop_ex p

lemma prob_ex_le [Finite Ω] [Finite I] (p : I → Ω → Prop) {b : ℝ}
    (h : ∀ i, prob (p i) ≤ b) :
    prob (fun ω => ∃ i, p i ω) ≤ (Nat.card I : ℝ) * b := by
  let := Fintype.ofFinite I
  refine (prob_ex p).trans ?_
  simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

lemma prob_univ [Finite I] [Nonempty I] : prob (fun _ : I => True) = 1 := by
  unfold prob
  have h : 0 < (Nat.card I : ℝ) := by exact_mod_cast Nat.card_pos
  rw [pop_univ, div_self h.ne']

lemma prob_not [Finite I] [Nonempty I] (p : I → Prop) :
    prob (fun i => ¬ p i) = 1 - prob p := by
  rw [eq_sub_iff_add_eq, ← prob_univ (I := I)]
  unfold prob
  rw [← add_div, ← Nat.cast_add]
  congr 2
  simpa only [true_and] using pop_sdiff_add (q := p) (p := fun _ => True) (fun _ _ => trivial)

lemma prob_pi [Fintype I] (q : I → J → Prop) :
    prob (fun f : I → J => ∀ i, q i (f i)) = ∏ i, prob (q i) := by
  let e : {f : I → J // ∀ i, q i (f i)} ≃ (∀ i, Subtype (q i)) :=
    ⟨fun f i => ⟨f.1 i, f.2 i⟩, fun g => ⟨fun i => g i, fun i => (g i).2⟩,
     fun _ => rfl, fun _ => rfl⟩
  unfold prob pop
  rw [Nat.card_congr e, Nat.card_pi, Nat.card_pi, Nat.cast_prod, Nat.cast_prod,
    Finset.prod_div_distrib]

lemma prob_const [Finite I] (b : J → Prop) :
    prob (fun f : I → J => ∀ i, b (f i)) = (prob b) ^ Nat.card I := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using prob_pi (fun _ : I => b)

/-- Probability that a specified mask maps inside another under iid sampling. -/
lemma prob_cut [Finite I] [Finite J] [Nonempty J] (a : I → Prop) (b : J → Prop) :
    prob (fun f : I → J => ∀ i, a i → b (f i)) = (prob b) ^ pop a := by
  let := Fintype.ofFinite I
  rw [prob_pi (fun i j => a i → b j), pop_eq, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases h : a i <;> simp [h, prob_univ]

open Real

lemma mask_enumerate [Fintype I] (x : ℝ) :
    ∑ p : I → Prop, x ^ pop p = (1 + x) ^ Nat.card I := by
  simp only [pop_eq, ← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun (_ : I) (b : Prop) => x ^ if b then 1 else 0)]
  have h : (Finset.univ : Finset Prop) = {False, True} := by ext; simp; tauto
  simp [h, Nat.card_eq_fintype_card]

/-- Support count bound, at a small size. -/
lemma card_masks [Finite I] (s : (I → Prop) → Prop) (k : ℕ)
    (hs : ∀ p, s p → pop p ≤ k) (hk : 0 < k) (le : k ≤ Nat.card I) :
    (Nat.card (Subtype s) : ℝ) ≤ (4 * (Nat.card I : ℝ) / k) ^ k := by
  let := Fintype.ofFinite I
  let x : ℝ := k / (Nat.card I : ℝ)
  have hx : 0 < x := by money
  have h1 : x ≤ 1 := by money
  apply le_of_mul_le_mul_right _ (pow_pos hx k)
  calc
    _ = ∑ p, if s p then x ^ k else 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
      simp
    _ ≤ ∑ p : I → Prop, x ^ pop p := by
      refine Finset.sum_le_sum fun p _ => ?_
      split
      · exact pow_le_pow_of_le_one hx.le h1 (hs _ ‹_›)
      · positivity
    _ = (1 + x) ^ Nat.card I := mask_enumerate x
    _ ≤ exp x ^ Nat.card I := by
      gcongr; linarith [add_one_le_exp x]
    _ ≤ _ := by
      rw [← exp_nat_mul, ← mul_pow]
      money

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
