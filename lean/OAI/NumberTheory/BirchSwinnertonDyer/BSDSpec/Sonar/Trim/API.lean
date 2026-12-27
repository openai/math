module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Deck.Noise
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Deck.Select
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Deck.Decode


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim

open Matrix

variable {n : ℕ}

theorem hs_zero : hs (0 : Sq n) = 0 := by
  exact @Deck.hs_zero n

theorem hs_nonneg : ∀ (A : Sq n), 0 ≤ hs A := by
  exact @Deck.hs_nonneg n

theorem hs_neg : ∀ (A : Sq n), hs (-A) = hs A := by
  exact @Deck.hs_neg n

theorem hs_smul : ∀ (c : ℂ) (A : Sq n), hs (c • A) = ‖c‖ * hs A := by
  exact @Deck.hs_smul n

theorem hs_add : ∀ (A B : Sq n), hs (A+B) ≤ hs A + hs B := by
  exact @Deck.hs_add n

theorem hs_sub : ∀ (A B : Sq n), hs (A-B) ≤ hs A + hs B := by
  exact @Deck.hs_sub n

theorem hs_sum : ∀ {ι : Type*} (s : Finset ι) (F : ι → Sq n),
    hs (∑ i ∈ s, F i) ≤ ∑ i ∈ s, hs (F i) := by
  exact @Deck.hs_sum n

theorem continuous_hs : Continuous (hs : Sq n → ℝ) := by
  exact @Deck.continuous_hs n

theorem fourth_zero : fourth (0 : Sq n) = 0 := by
  exact @Deck.fourth_zero n

theorem fourth_nonneg : ∀ (A : Sq n), 0 ≤ fourth A := by
  exact @Deck.fourth_nonneg n

theorem fourth_neg : ∀ (A : Sq n), fourth (-A) = fourth A := by
  exact @Deck.fourth_neg n

theorem fourth_smul : ∀ (c : ℂ) (A : Sq n), fourth (c • A) = ‖c‖ * fourth A := by
  exact @Deck.fourth_smul n

theorem fourth_add : ∀ (A B : Sq n), fourth (A+B) ≤ fourth A + fourth B := by
  exact @Deck.fourth_add n

theorem fourth_sub : ∀ (A B : Sq n), fourth (A-B) ≤ fourth A + fourth B := by
  exact @Deck.fourth_sub n

theorem fourth_sum : ∀ {ι : Type*} (s : Finset ι) (F : ι → Sq n),
    fourth (∑ i ∈ s, F i) ≤ ∑ i ∈ s, fourth (F i) := by
  exact @Deck.fourth_sum n

theorem continuous_fourth : Continuous (fourth : Sq n → ℝ) := by
  exact @Deck.continuous_fourth n

theorem nuclear_zero : nuclear (0 : Sq n) = 0 := by
  exact @Deck.nuclear_zero n

theorem nuclear_nonneg : ∀ (A : Sq n), 0 ≤ nuclear A := by
  exact @Deck.nuclear_nonneg n

theorem nuclear_neg : ∀ (A : Sq n), nuclear (-A) = nuclear A := by
  exact @Deck.nuclear_neg n

theorem nuclear_smul : ∀ (c : ℂ) (A : Sq n), nuclear (c • A) = ‖c‖ * nuclear A := by
  exact @Deck.nuclear_smul n

theorem nuclear_add : ∀ (A B : Sq n), nuclear (A+B) ≤ nuclear A + nuclear B := by
  exact @Deck.nuclear_add n

theorem nuclear_sub : ∀ (A B : Sq n), nuclear (A-B) ≤ nuclear A + nuclear B := by
  exact @Deck.nuclear_sub n

theorem nuclear_sum : ∀ {ι : Type*} (s : Finset ι) (F : ι → Sq n),
    nuclear (∑ i ∈ s, F i) ≤ ∑ i ∈ s, nuclear (F i) := by
  exact @Deck.nuclear_sum n

theorem continuous_nuclear : Continuous (nuclear : Sq n → ℝ) := by
  exact @Deck.continuous_nuclear n

theorem hs_sq : ∀ (A : Sq n), hs A ^ 2 = (∑ i, ∑ j, ‖A i j‖ ^ 2) / n := by
  exact @Deck.hs_sq n

theorem fourth_pow : ∀ (A : Sq n), fourth A ^ 4 = (∑ i, ∑ j, ‖(A * Aᴴ) i j‖ ^ 2) / n := by
  exact @Deck.fourth_pow n

theorem nuclear_of_rank_one : ∀ {A : Sq n} {K : ℝ},
    A.rank ≤ 1 → 0 ≤ K → (∀ i j, ‖A i j‖ ≤ K) → nuclear A ≤ K := by
  exact @Deck.nuclear_of_rank_one n

theorem nuclear_le_hs : ∀ (A : Sq n), nuclear A ≤ hs A := by
  exact @Deck.nuclear_le_hs n

theorem hs_le_fourth : ∀ (A : Sq n), hs A ≤ fourth A := by
  exact @Deck.hs_le_fourth n

theorem trimming : Trimming := by
  exact @Deck.trimming

theorem reading_zero : ∀ {C : ℝ}, 1 ≤ C → reading C (0 : Sq n) = 0 := by
  exact @Deck.reading_zero n

theorem Fits.blurs : ∀ {W : Set ℂ} {ρ : ℂ → ℂ} {r v b : ℝ} {obs : Report},
    Fits W ρ r v b obs → (W ∩ Function.support ρ).Finite →
    ∀ {K L : ℝ}, 0 ≤ K → K ≤ L →
    ∀ {F : ℂ → Sq n}, (∀ z, (F z).rank ≤ 1) → (∀ i j, Test W K L (fun z => F z i j)) →
      Blurs (observe obs F - (∑' z, ρ z • F z)) r (2*(v*K+b*L)) := by
  exact @Deck.fits_blurs n

theorem decoder : ∀ {C : ℝ}, 1 ≤ C →
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ {n : ℕ} {M P : Sq n} {r η : ℝ}, fourth M ≤ C * hs M →
        0 ≤ r → r ≤ c → Blurs (P-M) (r*n) η →
        (|reading C P - hs M| ≤
          K * (hs M * r ^ (1/2 : ℝ) + hs M ^ (1/3 : ℝ) * η ^ (2/3 : ℝ) + η)) ∧
        (∀ {T : Sq n}, Sonar.Trim C P T → hs (T-M) ≤
          K * (hs M * r ^ (1/4 : ℝ) + hs M ^ (2/3 : ℝ) * η ^ (1/3 : ℝ) + η)) := by
  exact @Deck.decoder

section Blurs

variable {A B : Sq n} {r η s δ : ℝ}

theorem Blurs.r_nonneg (h : Blurs A r η) : 0 ≤ r := by
  obtain ⟨_, hr, _⟩ := h
  exact (Nat.cast_nonneg _).trans hr

theorem Blurs.η_nonneg (h : Blurs A r η) : 0 ≤ η := by
  obtain ⟨_, _, hη⟩ := h
  exact (nuclear_nonneg _).trans hη

theorem Blurs.mono (h : Blurs A r η) (hr : r ≤ s) (hη : η ≤ δ) : Blurs A s δ := by
  obtain ⟨U, hU, e⟩ := h
  exact ⟨U, hU.trans hr, e.trans hη⟩

theorem Blurs.add (h : Blurs A r η) (k : Blurs B s δ) : Blurs (A+B) (r+s) (η+δ) := by
  obtain ⟨U, hU, e⟩ := h
  obtain ⟨V, hV, f⟩ := k
  refine ⟨U+V, le_trans ?_ (add_le_add hU hV), ?_⟩
  · exact_mod_cast Deck.rank_add_le U V
  rw [show A+B-(U+V) = (A-U)+(B-V) by abel]
  exact (nuclear_add _ _).trans (add_le_add e f)

theorem Blurs.neg (h : Blurs A r η) : Blurs (-A) r η := by
  obtain ⟨U, hU, e⟩ := h
  refine ⟨-U, by simpa [Deck.rank_neg] using hU, ?_⟩
  rw [show -A - -U = -(A-U) by abel, nuclear_neg]
  exact e

theorem Blurs.sub (h : Blurs A r η) (k : Blurs B s δ) : Blurs (A-B) (r+s) (η+δ) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem blurs_of_nuclear (h : nuclear A ≤ η) : Blurs A 0 η :=
  ⟨0, by simp, by simpa using h⟩

theorem blurs_of_rank (h : (A.rank : ℝ) ≤ r) : Blurs A r 0 :=
  ⟨A, h, by simp [nuclear_zero]⟩

end Blurs

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim
