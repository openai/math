module

public import OAI.Geometry.Langlands.EF.Obar
public import OAI.Geometry.Langlands.EF.Precision
import OAI.Geometry.Langlands.EF.PrecisionLemmas
import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
# Trimming a four-bar expansion
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Obar

/-- Keep the leaf if each of four caps is respected. The caps are chosen
so that at the first failure, the running signed shift is greater than
`Z` or less than `-Z`, as appropriate for the step. -/
abbrev Keep (Z : ℕ) (w : Weight) : Prop :=
  w.1.1 ≤ Z ∧ w.1.2 ≤ 2 * Z ∧ w.2.1 ≤ 3 * Z ∧ w.2.2 ≤ 5 * Z

lemma Keep.mass_le {Z : ℕ} {w : Weight} (h : Keep Z w) : mass w ≤ 11 * Z := by
  rcases h with ⟨_, _, _, _⟩
  unfold mass
  omega

lemma abs_shift_le_mass (w : Weight) : |shift w| ≤ mass w := by
  unfold shift signed mass
  rw [abs_le]
  omega

variable {ι : Type} {w : ι → Weight} {s : ι → ℤ}

private lemma high {α : Type} (Z : ℕ) (pre : ι → α) (p : α → Prop) [DecidablePred p]
    (cost : α → ℤ) (tail : ι → ℤ)
    (test : ∀ f : α → ℤ, integral (∑ᶠ i, 2 ^ tail i * (s i : ℚ) * (f (pre i) : ℚ)))
    (split : ∀ i, shift (w i) = tail i + cost (pre i))
    (exit : ∀ a, p a → (Z : ℤ) ≤ cost a) :
    ∃ z : ℤ, (∑ᶠ i, if p (pre i) then 2 ^ shift (w i) * (s i : ℚ) else 0) = 2 ^ Z * (z : ℚ) := by
  obtain ⟨z, hz⟩ := test (fun a => if p a then 2 ^ (cost a - Z).toNat else 0)
  refine ⟨z, ?_⟩
  rw [← hz, mul_finsum]
  apply finsum_congr
  intro i
  by_cases h : p (pre i)
  · have e : cost (pre i) = Z + ((cost (pre i) - Z).toNat : ℤ) := by
      have := exit _ h
      omega
    rw [ite_eq_left h, ite_eq_left h, Int.cast_pow, Int.cast_ofNat, split,
      zpow_add₀ (by decide : (2 : ℚ) ≠ 0)]
    conv_lhs => rw [e, zpow_add₀ (by decide : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
    ac_rfl
  · simp [h]

private lemma low {α : Type} {h : ℕ}
    (Z : ℕ) (pre : ι → α) (p : α → Prop) [DecidablePred p]
    (cost : α → ℤ) (tail : ι → ℤ)
    (test : ∀ (f : α → ℚ) (b : ℚ), (∀ a, |f a| ≤ b) →
      |∑ᶠ i, 2 ^ tail i * (s i : ℚ) * f (pre i)| ≤ 2 ^ h * b)
    (split : ∀ i, shift (w i) = tail i + cost (pre i))
    (exit : ∀ a, p a → cost a ≤ -(Z : ℤ) - 1) :
    |∑ᶠ i, if p (pre i) then 2 ^ shift (w i) * (s i : ℚ) else 0| ≤
      2 ^ h * 2 ^ (-(Z : ℤ) - 1) := by
  let f : α → ℚ := fun a => if p a then 2 ^ cost a else 0
  have bound (a) : |f a| ≤ 2 ^ (-(Z : ℤ) - 1) := by
    unfold f
    split
    · rw [abs_of_nonneg (zpow_nonneg (by decide) _)]
      exact zpow_le_zpow_right₀ (by decide) (exit a ‹_›)
    · rw [abs_zero]
      exact zpow_nonneg (by decide) _
  refine le_trans (le_of_eq ?_) (test f _ bound)
  apply congrArg abs
  apply finsum_congr
  intro i
  unfold f
  split
  · rw [split i, zpow_add₀ (by decide : (2 : ℚ) ≠ 0)]
    ac_rfl
  · simp

variable [Finite ι] {x : ℤ} {h : ℕ}

private lemma leaf_test (hx : Four h w x s) (f : Weight → ℚ) (b : ℚ)
    (bound : ∀ a, |f a| ≤ b) :
    |∑ᶠ i, 2 ^ (0 : ℤ) * (s i : ℚ) * f (w i)| ≤ 2 ^ h * b := by
  simp only [zpow_zero, one_mul]
  refine (FS.abs_sum_le _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right hx.l1 ((abs_nonneg _).trans (bound 0)))
  rw [finsum_mul]
  apply FS.sum_le
  intro i
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _)

private lemma raw_trim (hx : Four h w x s) (Z : ℕ) :
    ∃ z : ℤ,
      |(x : ℚ) -
        (∑ᶠ i, if Keep Z (w i) then 2 ^ shift (w i) * (s i : ℚ) else 0) -
        2 ^ Z * (z : ℚ)| ≤ 2 ^ (-((Z : ℤ) - h)) := by
  -- Split the difference into four sums by first exit.
  let part (p : Weight → Prop) [DecidablePred p] :=
    ∑ᶠ i, if p (w i) then 2 ^ shift (w i) * (s i : ℚ) else 0

  let a (x : ℕ) := ¬ x ≤ Z
  let b (x : Pair) := x.1 ≤ Z ∧ ¬ x.2 ≤ 2 * Z
  let c (x : Pair × ℕ) := x.1.1 ≤ Z ∧ x.1.2 ≤ 2 * Z ∧ ¬ x.2 ≤ 3 * Z
  let d (x : Weight) := x.1.1 ≤ Z ∧ x.1.2 ≤ 2 * Z ∧ x.2.1 ≤ 3 * Z ∧ ¬ x.2.2 ≤ 5 * Z
  let A := part fun x => a x.1.1
  let B := part fun x => b x.1
  let C := part fun x => c (x.1, x.2.1)
  let D := part d
  have diff : (x : ℚ) - part (Keep Z) = A + C + (B + D) := by
    simp only [A, B, C, D, part, hx.identity, ← FS.sum_sub, ← FS.sum_add]
    apply finsum_congr
    intro i
    simp only [Keep, a, b, c, d]
    by_cases h1 : (w i).1.1 ≤ Z
    · simp only [h1, true_and, not_true_eq_false, ↓reduceIte]
      by_cases h2 : (w i).1.2 ≤ 2 * Z
      · simp only [h2, true_and, not_true_eq_false, ↓reduceIte]
        by_cases h3 : (w i).2.1 ≤ 3 * Z
        · by_cases h4 : (w i).2.2 ≤ 5 * Z <;> simp [h3, h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]

  -- High and low estimates.
  obtain ⟨z, hz⟩ : ∃ z : ℤ, A = 2 ^ Z * (z : ℚ) :=
    high (w := w) Z (fun i => (w i).1.1) a (fun x => x) _ hx.pos₁
      (by intro; simp only [shift, signed]; omega)
      (by intro; unfold a; omega)
  obtain ⟨v, hv⟩ : ∃ v : ℤ, C = 2 ^ Z * (v : ℚ) :=
    high (w := w) Z (fun i => ((w i).1, (w i).2.1)) c (fun x => signed x.1 + x.2) _ hx.pos₂
      (by intro; simp only [shift, signed]; omega)
      (by intro; unfold signed c; omega)
  have hb : |B| ≤ 2 ^ h * 2 ^ (-(Z : ℤ) - 1) :=
    low (w := w) Z (fun i => (w i).1) b signed _ hx.neg
      (by intro; unfold shift; omega)
      (by intro; unfold signed b; omega)
  have hd : |D| ≤ 2 ^ h * 2 ^ (-(Z : ℤ) - 1) :=
    low Z w d shift (fun _ => 0) (leaf_test hx)
      (fun _ => (zero_add _).symm)
      (by intro; unfold shift signed d; omega)

  refine ⟨z + v, ?_⟩
  change |(x : ℚ) - part (Keep Z) - _| ≤ _
  rw [diff, Int.cast_add, mul_add, ← hz, ← hv, add_sub_cancel_left]
  refine (abs_add_le _ _).trans ((add_le_add hb hd).trans ?_)
  apply le_of_eq
  rw [← mul_two, ← zpow_natCast, ← zpow_add₀ (by decide : (2 : ℚ) ≠ 0),
    ← zpow_add_one₀ (by decide : (2 : ℚ) ≠ 0)]
  exact congrArg (fun j : ℤ => (2 : ℚ) ^ j) (by omega)

/-- Trim shifts in a four-bar expansion. -/
lemma Four.trim (hx : Four h w x s) (Z : ℕ) :
    Noise ((Z : ℤ) - h)
      ((x : ℚ) - ∑ᶠ i, if Keep Z (w i) then 2 ^ shift (w i) * (s i : ℚ) else 0) := by
  obtain ⟨z, hz⟩ := raw_trim hx Z
  have hgrain : Grain Z (2 ^ Z * (z : ℚ)) := ⟨z, by rw [zpow_natCast]⟩
  exact ⟨_, hgrain.mono (by omega), hz⟩

end OAI.Geometry.Langlands.EF.Obar
