module
public import OAI.NumberTheory.HeckeWeil.Information.Law

/-!
# Information inequalities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Information
open Finset Real
open scoped BigOperators Classical

variable {A B α β γ : Type*}

section
variable [Finite A]

/-- Monotonicity under refinement. -/
lemma info_mono {f : A → α} {g : A → β}
    (h : ∀ a b, g a = g b → f a = f b) : info f ≤ info g := by
  let := Fintype.ofFinite A
  rw [info_eq_expect, info_eq_expect]
  refine expect_le_expect fun a _ => neg_le_neg <| log_le_log (mass_pos g a) ?_
  unfold mass
  exact prob_mono (fun b => h b a)

lemma info_map_le (f : A → α) (g : α → β) :
    info (fun a => g (f a)) ≤ info f :=
  info_mono (fun _ _ => congrArg g)

lemma info_map (f : A → α) {g : α → β} (h : Function.Injective g) :
    info (fun a => g (f a)) = info f :=
  (info_map_le ..).antisymm (info_mono (fun _ _ hx => h hx))

lemma info_neg [AddGroup α] (f : A → α) :
    info (fun a => -(f a)) = info f :=
  info_map f neg_injective

lemma info_const [Nonempty A] (i : α) : info (fun _ : A => i) = 0 := by
  let := Fintype.ofFinite A
  rw [info_eq_expect]
  simp [mass_eq_expect]

lemma info_le_log_source [Nonempty A] (f : A → α) : info f ≤ log (Nat.card A) :=
  (info_mono (g := fun a => a) (fun _ _ => congrArg f)).trans_eq (uniform_id A).info_eq

end

section
variable [Fintype A] [Nonempty A]

/-- Log inequality comparing true mass with coding weights `w`; allows
a small Kraft-sum excess. -/
lemma info_sub_cross_le (f : A → α) (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : ∀ a, 0 < w (f a))
    {s : Finset α} (hs : ∀ a, f a ∈ s) :
    info f - (𝔼 a, -log (w (f a))) ≤ ∑ i ∈ s, w i - 1 := by
  rw [info_eq_expect, ← expect_sub_distrib]
  rw [expect_of_mass f (fun i => -log (mass f i) - -log (w i)) hs,
    ← sum_mass_of f hs, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hi
    have h := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (hpos a) (mass_pos f a))) (mass_nonneg f (f a))
    rw [log_div (hpos a).ne' (mass_pos f a).ne', mul_sub _ (_ / _),
      mul_div_cancel₀ _ (mass_pos f a).ne', mul_one] at h
    simpa only [neg_sub_neg] using h
  · rw [mass_zero_of_notMem hi, zero_mul, sub_zero]
    exact hw i

/-- The Gibbs inequality. -/
lemma info_le_cross (f : A → α) (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : ∀ a, 0 < w (f a))
    {s : Finset α} (hs : ∀ a, f a ∈ s) (hsum : ∑ i ∈ s, w i ≤ 1) :
    info f ≤ 𝔼 a, -log (w (f a)) :=
  sub_nonpos.mp ((info_sub_cross_le f w hw hpos hs).trans (sub_nonpos.mpr hsum))

end

section
variable [Finite A] [Nonempty A]

lemma info_le_log_card (f : A → α) {s : Finset α} (hs : ∀ a, f a ∈ s) :
    info f ≤ log s.card := by
  let := Fintype.ofFinite A
  have : 0 < (s.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_, hs Classical.ofNonempty⟩)
  have h := info_le_cross f (fun _ => (s.card : ℝ)⁻¹)
    (fun _ => by positivity) (fun _ => by positivity) hs
    (by simp [mul_inv_cancel₀ this.ne'])
  simpa using h

lemma info_le_log_range (f : A → α) : info f ≤ log (Nat.card (Set.range f)) := by
  simpa [← Set.ncard_eq_toFinset_card] using
    info_le_log_card f (s := (Set.finite_range f).toFinset) (by simp)

lemma info_le_log_target [Finite α] (f : A → α) :
    info f ≤ log (Nat.card α) := by
  let := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, ← card_univ]
  exact info_le_log_card f (fun _ => mem_univ _)

/-- Subadditivity. -/
lemma info_pair (f : A → α) (g : A → β) :
    info (fun a => (f a, g a)) ≤ info f + info g := by
  let := Fintype.ofFinite A
  refine (info_le_cross (fun a => (f a, g a)) (fun i => mass f i.1 * mass g i.2)
    (fun i => mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
    (fun a => mul_pos (mass_pos f a) (mass_pos g a))
    (s := (Set.finite_range f).toFinset ×ˢ (Set.finite_range g).toFinset)
    (by simp) ?_).trans_eq ?_
  · rw [sum_product, ← sum_mul_sum, sum_mass_of _ (by simp), sum_mass_of _ (by simp)]
    simp
  · rw [info_eq_expect, info_eq_expect, ← expect_add_distrib]
    refine expect_congr rfl fun a _ => ?_
    rw [log_mul (mass_pos f a).ne' (mass_pos g a).ne', neg_add]

lemma info_map₂_le (f : A → α) (g : A → β) (k : α → β → γ) :
    info (fun a => k (f a) (g a)) ≤ info f + info g :=
  (info_map_le (fun a => (f a, g a)) (fun p => k p.1 p.2)).trans (info_pair ..)

lemma info_add_le [Add α] (f g : A → α) :
    info (fun a => f a + g a) ≤ info f + info g :=
  info_map₂_le f g (· + ·)

lemma info_sub_le [Sub α] (f g : A → α) :
    info (fun a => f a - g a) ≤ info f + info g :=
  info_map₂_le f g (· - ·)

lemma info_prod [Finite B] [Nonempty B] (f : A → α) (g : B → β) :
    info (fun x : A × B => (f x.1, g x.2)) = info f + info g := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  rw [info_eq_expect, info_eq_expect, info_eq_expect, expect_prod]
  simp_rw [mass_prod]
  have hadd (a : A) (b : B) :
      -log (mass f (f a) * mass g (g b)) =
      -log (mass f (f a)) + -log (mass g (g b)) := by
    rw [log_mul (mass_pos f a).ne' (mass_pos g b).ne', neg_add]
  simp_rw [hadd, expect_add_distrib, Fintype.expect_const]

/-- If the event `bad` is rare and there are at most `u` possible values
otherwise, pay log u plus a correction based on a bound `v` on total range.
`δ` can be tuned, e.g., set to the probability if nonzero. -/
lemma info_le_rare (f : A → α) (bad : A → Prop) (s : Finset α)
    (hs : ∀ a, ¬ bad a → f a ∈ s)
    {u v δ : ℝ} (hu : (s.card : ℝ) ≤ u) (u_one : 1 ≤ u)
    (hv : (Nat.card (Set.range f) : ℝ) ≤ v)
    (δ_pos : 0 < δ) :
    info f ≤ log u + δ + prob bad * (log v - log δ) := by
  let := Fintype.ofFinite A
  let t := (Set.finite_range f).toFinset
  have hv' : (t.card : ℝ) ≤ v := by
    simpa only [t, Nat.card_eq_fintype_card, Set.Finite.card_toFinset] using hv
  have v_one : 1 ≤ v := le_trans (by exact_mod_cast Nat.card_pos) hv
  have u_pos := zero_lt_one.trans_le u_one
  have v_pos := zero_lt_one.trans_le v_one
  let w := fun i => (if i ∈ s then u⁻¹ else 0) + δ / v
  have hw (i) : δ / v ≤ w i :=
    le_add_of_nonneg_left (by split <;> positivity)
  have pos (i) : 0 < w i := (div_pos δ_pos v_pos).trans_le (hw i)
  have tot : ∑ i ∈ t, w i ≤ 1 + δ := by
    dsimp [w]
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    apply add_le_add
    · rw [← div_eq_mul_inv, div_le_one u_pos]
      refine le_trans (Nat.cast_le.mpr ?_) hu
      exact card_le_card fun i hi => (mem_filter.mp hi).2
    · exact (mul_le_mul_of_nonneg_right hv' (div_nonneg δ_pos.le v_pos.le)).trans_eq
        (mul_div_cancel₀ _ v_pos.ne')
  have pay : (𝔼 a, -log (w (f a))) ≤ log u + prob bad * (log v - log δ) := by
    rw [prob_eq_expect, expect_mul, ← Fintype.expect_const (ι := A) (log u),
      ← expect_add_distrib]
    refine expect_le_expect fun a _ => ?_
    split_ifs with h
    · rw [one_mul]
      refine le_add_of_nonneg_of_le (log_nonneg u_one) ?_
      rw [← neg_sub, ← log_div δ_pos.ne' v_pos.ne', neg_le_neg_iff]
      exact log_le_log (div_pos δ_pos v_pos) (hw _)
    · rw [zero_mul, add_zero, neg_le, ← log_inv]
      refine log_le_log (inv_pos.mpr u_pos) ?_
      simpa [w, hs a h] using (show 0 ≤ δ / v by positivity)
  have h := info_sub_cross_le f w (fun i => (pos i).le) (fun _ => pos _)
    (s := t) (by simp [t])
  linarith only [h, tot, pay]

lemma info_le_sparse (f : A → α) (i : α) {v δ : ℝ}
    (hv : (Nat.card (Set.range f) : ℝ) ≤ v) (δ_pos : 0 < δ) :
    info f ≤ δ + prob (fun a => f a ≠ i) * (log v - log δ) := by
  simpa using info_le_rare f (fun a => f a ≠ i) {i} (by simp)
    (by simp) le_rfl hv δ_pos

/-- Sparse-output bound with square-root loss. -/
lemma info_le_sqrt (f : A → α) (i : α) {v : ℝ}
    (hv : (Nat.card (Set.range f) : ℝ) ≤ v) :
    let p := prob (fun a => f a ≠ i)
    info f ≤ 2 * √p + p * log v := by
  intro p
  rcases (show 0 ≤ p from prob_nonneg _).eq_or_lt with hp | hp
  · have : f = fun _ => i := by
      ext a; by_contra ha
      exact (prob_pos (p := fun a => f a ≠ i) ha).ne hp
    rw [← hp, this]
    simp [info_const]
  have h : -p * log (√p) ≤ √p := by
    rw [neg_mul, ← mul_neg, ← log_inv]
    refine (mul_le_mul_of_nonneg_left
      ((log_le_sub_one_of_pos (show 0 < (√p)⁻¹ by positivity)).trans (sub_le_self _ zero_le_one))
      hp.le).trans_eq ?_
    rw [← div_eq_mul_inv, div_eq_iff (by positivity), mul_self_sqrt hp.le]
  refine (info_le_sparse f i hv (δ := √p) (by positivity)).trans ?_
  change √p + p * _ ≤ _
  linarith only [h]

omit [Nonempty A] in
lemma card_range_le_source (f : A → α) :
    (Nat.card (Set.range f) : ℝ) ≤ Nat.card A :=
  Nat.cast_le.mpr (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)

omit [Finite A] [Nonempty A] in
lemma card_range_le_target [Finite α] (f : A → α) :
    (Nat.card (Set.range f) : ℝ) ≤ Nat.card α :=
  Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective)

end

end OAI.NumberTheory.HeckeWeil.Information
