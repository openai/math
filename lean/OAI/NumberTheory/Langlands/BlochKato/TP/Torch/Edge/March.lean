module

public import Mathlib.Order.ModularLattice
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A two-flag telescope
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Edge

open Filter

lemma march_real {A B r : ℝ} (h : A ≤ B) (hr : 0 < r)
    {P : ℝ → Prop} (hA : P A)
    (step : ∀ s t, A ≤ s → s ≤ t → t ≤ B → t-s ≤ r → P s → P t) : P B := by
  have haux (n : ℕ) (t : ℝ) (ht : A ≤ t) (ht' : t ≤ B)
      (hnear : t ≤ A + n*r) : P t := by
    induction n generalizing t with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero] at hnear
      rw [le_antisymm hnear ht]
      exact hA
    | succ n ih =>
      rcases le_or_gt t (A + n*r) with h'|h'
      · exact ih t ht ht' h'
      · have h₁ : A ≤ A + n*r := le_add_of_nonneg_right (by positivity)
        rw [Nat.cast_succ] at hnear
        exact step _ _ h₁ h'.le ht' (by linarith)
          (ih _ h₁ (h'.le.trans ht') le_rfl)
  obtain ⟨n,hn⟩ := exists_nat_gt ((B-A)/r)
  exact haux n B h le_rfl (by linarith [(div_lt_iff₀ hr).mp hn])

variable {L : Type*} [CompleteLattice L] [IsModularLattice L]

lemma march_once {X Y p p' q q' : L}
    (h₁ : X ≤ p ⊔ (Y ⊓ q)) (h₂ : X ≤ p' ⊔ q')
    (hp : p' ≤ p) (hq : q ≤ q') (hy : p ⊓ q' ≤ Y) :
    X ≤ p' ⊔ (Y ⊓ q') := by
  have h : Y ⊓ q ≤ q' := inf_le_right.trans hq
  have hi : q' ⊓ (p ⊔ (Y ⊓ q)) ≤ Y := by
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ h]
    exact sup_le inf_le_left hy
  refine (le_inf h₂ h₁).trans ?_
  rw [sup_inf_assoc_of_le _ (hp.trans le_sup_left)]
  exact sup_le_sup le_rfl (le_inf hi inf_le_left)

lemma march {ι : Type*} {l : Filter ι} {A B r : ℝ} (h : A ≤ B) (hr : 0 < r)
    {X Y : ι → L} {p q : ι → ℝ → L}
    (hp : ∀ i, Antitone (p i)) (hq : ∀ i, Monotone (q i))
    (hA : ∀ i, q i A = ⊥) (hB : ∀ i, p i B = ⊥)
    (hx : ∀ s ∈ Set.Icc A B, ∀ᶠ i in l, X i ≤ p i s ⊔ q i s)
    (hy : ∀ i s t, A ≤ s → s ≤ t → t ≤ B → t-s ≤ r → p i s ⊓ q i t ≤ Y i) :
    ∀ᶠ i in l, X i ≤ Y i := by
  suffices hh : ∀ᶠ i in l, X i ≤ p i B ⊔ (Y i ⊓ q i B) by
    filter_upwards [hh] with i hi
    rw [hB, bot_sup_eq] at hi
    exact hi.trans inf_le_left
  refine march_real h hr (P := fun s => ∀ᶠ i in l, X i ≤ p i s ⊔ (Y i ⊓ q i s)) ?_ ?_
  · filter_upwards [hx A ⟨le_rfl,h⟩] with i hi
    simpa only [hA, inf_bot_eq] using hi
  · intro s t hs hst ht hn ih
    filter_upwards [ih, hx t ⟨hs.trans hst,ht⟩] with i h₁ h₂
    exact march_once h₁ h₂ (hp _ hst) (hq _ hst) (hy i s t hs hst ht hn)

end Edge

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
