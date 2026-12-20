module
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter

/-- Eventually for sufficiently divisible (positive) D. -/
def divFilter : Filter ℕ where
  sets := {s | ∃ n : ℕ, 0 < n ∧ ∀ D, 0 < D → n ∣ D → D ∈ s}
  univ_sets := ⟨1, Nat.zero_lt_one, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨n, hn, h⟩ hst
    exact ⟨n, hn, fun _ h₁ h₂ => hst (h _ h₁ h₂)⟩
  inter_sets := by
    rintro s t ⟨m, hm, h⟩ ⟨n, hn, g⟩
    exact ⟨m*n, Nat.mul_pos hm hn, fun D hD h' =>
      ⟨h D hD (Nat.dvd_trans (Nat.dvd_mul_right ..) h'),
       g D hD (Nat.dvd_trans (Nat.dvd_mul_left ..) h')⟩⟩

lemma eventually_divFilter {P : ℕ → Prop} :
    (∀ᶠ D in divFilter, P D) ↔ ∃ n : ℕ, 0 < n ∧ ∀ D, 0 < D → n ∣ D → P D := Iff.rfl

lemma divFilter.eventually_pos : ∀ᶠ D in divFilter, 0 < D :=
  ⟨1, Nat.zero_lt_one, fun _ h _ => h⟩

lemma divFilter.eventually_dvd {n : ℕ} (hn : 0 < n) : ∀ᶠ D in divFilter, n ∣ D :=
  ⟨n, hn, fun _ _ h => h⟩

instance : divFilter.NeBot := by
  rw [neBot_iff]
  intro h
  have : ∀ᶠ _ in divFilter, False := by simp [h]
  obtain ⟨n, hn, h⟩ := eventually_divFilter.mp this
  exact h n hn (Nat.dvd_refl _)

lemma divFilter.le_atTop : divFilter ≤ atTop := by
  intro s hs
  obtain ⟨n, h⟩ := mem_atTop_sets.mp hs
  exact ⟨n+1, Nat.succ_pos _, fun D hD h' =>
    h D (Nat.le_trans (Nat.le_succ n) (Nat.le_of_dvd hD h'))⟩

end OAI.NumberTheory.BSD.RADCOM
