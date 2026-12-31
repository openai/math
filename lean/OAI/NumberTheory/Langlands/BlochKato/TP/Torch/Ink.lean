module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Speck

/-!
# Dirichlet ink

Absolute value estimates with finite-place sign control.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

structure Inky (p : Pin) (C : ℝ) (x : AlgClosure ℚ) : Prop where
  ne : x ≠ 0
  error (y : PinPoint) : |Real.log (y.abv x) - p y| ≤ C * speck y
  small (y : PinPoint) : y.rational ≠ noon → p y ≤ 0 → y.abv x ≤ 1
  large (y : PinPoint) : y.rational ≠ noon → 0 ≤ p y → 1 ≤ y.abv x

lemma Inky.unit {p C x} (h : Inky p C x) (y : PinPoint) (hy : y.rational ≠ noon)
    (hp : p y = 0) : y.abv x = 1 :=
  le_antisymm (h.small y hy hp.le) (h.large y hy hp.ge)

class InkAPI : Prop where
  ink_family (F : GField) (S : Finset (Place ℚ)) : ∃ C : ℝ, 0 < C ∧
    ∀ p : Pin, p.Through F → Pin.width p = 0 →
      (∀ y : PinPoint, y.rational ∉ S → p y = 0) →
        ∃ x : F, Inky p C (F.emb x)

export InkAPI (ink_family)

lemma support_pin (p : Pin) :
    ∃ S : Finset (Place ℚ), ∀ y : PinPoint, y.rational ∉ S → p y = 0 := by
  let T := {v | ∀ y : PinPoint, y.rational = v → p y = 0}
  have h : Tᶜ.Finite := p.finite
  refine ⟨h.toFinset, fun y hy => ?_⟩
  have hy' : y.rational ∈ T := by simpa using hy
  exact hy' y rfl

lemma ink_ray [InkAPI] {p : Pin} (F : GField) (hp : p.Through F) (hw : Pin.width p = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, ∃ x : F, Inky (r • p) C (F.emb x) := by
  obtain ⟨S,hS⟩ := support_pin p
  obtain ⟨C,hC,h⟩ := ink_family F S
  refine ⟨C,hC, fun r => h _ (hp.smul r) (by simp [hw]) (fun y hy => ?_)⟩
  simp [hS y hy]

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
