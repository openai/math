module
public import OAI.NumberTheory.EllipticRank.Oracle.Spec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle

/-!
## Defining a weak oracle before obtaining a full one

See Spec on the fallback. Just evaluate on the empty world when not Ready.
-/

theorem approx_exists {ι : Type u} (p : ι → Prop) (f : ι → ℝ)
    {ε : ℝ} (he : 0 < ε) (h : ∃ x, p x) (b : ∃ y, ∀ x, p x → f x ≤ y) :
    ∃ x, p x ∧ ∀ y, p y → f y ≤ f x + ε := by
  let s := {r | ∃ x, p x ∧ f x = r}
  have h₁ : s.Nonempty :=
    let ⟨x,hx⟩ := h
    ⟨f x, x,hx,rfl⟩
  have h₂ : BddAbove s := by
    obtain ⟨y,hy⟩ := b
    refine ⟨y,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hy t ht
  obtain ⟨r,⟨x,hx,rfl⟩,hx'⟩ := exists_lt_of_lt_csSup h₁ (sub_lt_self (sSup s) he)
  exact ⟨x,hx,fun y hy => (le_csSup h₂ ⟨y,hy,rfl⟩).trans (sub_lt_iff_lt_add.mp hx').le⟩

def blank : Worlds := ★((∅ : World))

theorem optimizeBlank (ε : ℝˢ) (he : 0 < ε) :
    ∃ p : Menu ⟶ᵢ Read,
      ∀ m : Menu, (∃ f, f ∈ m) → (∃ y, ∀ f ∈ m, f blank ≤ y) →
        p m ∈ m ∧ ∀ f ∈ m, f blank ≤ p m blank + ε := by

  unfold blank
  standardize with he
  classical
  have h (m : Reader → Prop) :
      ∃ g : Reader, (∃ f, m f) → (∃ y, ∀ f, m f → f ∅ ≤ y) →
        m g ∧ ∀ f, m f → f ∅ ≤ g ∅ + ε := by
    by_cases a : (∃ f, m f) ∧ (∃ y, ∀ f, m f → f ∅ ≤ y)
    · obtain ⟨x,h⟩ := approx_exists _ (fun f => f ∅) he a.1 a.2
      exact ⟨x,fun _ _ => h⟩
    exact ⟨0,fun h g => (a ⟨h,g⟩).elim⟩
  exact Classical.skolem.mp h

private def fallback (n : ¬Ready) : Observer Ready where
  eval f := f blank
  realize s _ _ _ := by
    obtain ⟨σ,hσ,e⟩ : ∃ σ : Hy Form,
        ★(Supports σ (fun _ => True)) ∧ ∀ f : Read, f blank = ★(σ f) := by
      standardize
      exact ⟨LinearMap.proj _, ⟨fun _ => rfl, fun _ _ _ h => h _ trivial⟩, fun _ => rfl⟩
    exact ⟨σ,hσ,fun h => (n h).elim,fun f _ => e f⟩

private theorem fallback_spec (n : ¬Ready) : Spec (fallback n) where
  opt s _ h := by
    have hp : 0 < precision := by unfold precision; dsimp only; trop
    have he : 0 < 1/precision^2 := by trop
    obtain ⟨p,hp⟩ := optimizeBlank _ he
    refine ⟨p, fun m hm => ?_⟩
    have hh := Observer.of_around h m hm
    change (∃ f, f ∈ m) ∧ ∀ f ∈ m, Box (f blank) at hh
    have u := hp m hh.1 ⟨precision, fun f hf => by linarith [(hh.2 f hf).1]⟩

    refine ⟨u.1, fun f hf => ?_⟩
    change Wins (p m blank) (f blank)
    unfold Wins
    linarith [u.2 f hf, mul_le_mul_of_nonneg_left (hh.2 f hf).1.le he.le]

theorem has : ∃ ω : Observer Ready, Spec ω := by
  by_cases h : Ready
  · rw [eq_true h]; exact h
  · exact ⟨_,fallback_spec h⟩

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
