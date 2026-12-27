module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Mask

/-! Median of the Hermitian part and its sensitivity. -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel

open Matrix
open scoped ComplexConjugate InnerProductSpace

variable {d : ℕ}

def herm (A : Mat (Fin d)) : Mat (Fin d) := (2 : ℂ)⁻¹ • (A + Aᴴ)

theorem hermitian (A : Mat (Fin d)) : (herm A).IsHermitian := by
  simp [IsHermitian, herm, add_comm]

def mid (hd : 0 < d) : Fin (Fintype.card (Fin d)) := ⟨d / 2, by rw [Fintype.card_fin]; omega⟩

def median (A : Mat (Fin d)) : ℝ :=
  if hd : 0 < d then (hermitian A).eigenvalues₀ (mid hd) else 0

def medAt (d : ℕ) (f : ℕ → ℕ → ℂ) : ℝ :=
  median (d := d) (Matrix.of fun i j => f i j)

theorem peek_herm (P : Mask (Fin d)) (A : Mat (Fin d)) :
    (P.peek (herm A)).re = (P.peek A).re := by
  rw [herm, map_smul, map_add, P.peek_conjTranspose, smul_eq_mul]
  norm_num [Complex.mul_re]
  ring

/-- A list of ≤ half the dimension many constraints, so any mask
annihilating the list sees (after multiplying by `g`) on average
at least `g` times the median. -/
theorem blockers (hd : 0 < d) (A : Mat (Fin d)) (g : ℝ) :
    ∃ S : Finset (Fin d → ℂ), S.card ≤ (if 0 ≤ g then d - 1 - d / 2 else d / 2) ∧
      ∀ P : Mask (Fin d), (∀ v ∈ S, P.kills v) →
        P.dim * (g * median A) ≤ g * (P.peek A).re := by
  classical
  let sym := isSymmetric_toEuclideanLin_iff.mpr (hermitian A)
  let b := sym.eigenvectorBasis finrank_euclideanSpace
  let t := if 0 ≤ g then Finset.Ioi (mid hd) else Finset.Iio (mid hd)
  refine ⟨t.image (fun i => (b i).ofLp), Finset.card_image_le.trans ?_, fun P kill => ?_⟩
  · by_cases hg : 0 ≤ g
    · simp [t, hg, Fin.card_Ioi, mid]
    · simp [t, hg, Fin.card_Iio, mid]
  rw [← peek_herm, median, _root_.dite_eq_left hd]
  apply P.peek_ge_eigen b (hermitian A).eigenvalues₀ (sym.apply_eigenvectorBasis _)
  intro i
  by_cases hi : i ∈ t
  · exact .inr (kill _ (Finset.mem_image_of_mem _ hi))
  have anti := (hermitian A).eigenvalues₀_antitone
  left
  by_cases hg : 0 ≤ g
  · exact mul_le_mul_of_nonneg_left (anti (by simpa [t, hg] using hi)) hg
  · exact mul_le_mul_of_nonpos_left (anti (by simpa [t, hg] using hi)) (le_of_not_ge hg)

private theorem median_sub {A B : Mat (Fin d)} {e : ℝ}
    (h : ∀ i j, ‖A i j - B i j‖ ≤ e) :
    median A - median B ≤ d ^ 2 * e := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp [median]
  obtain ⟨s, hs, ha⟩ := blockers hd A 1
  obtain ⟨t, ht, hb⟩ := blockers hd B (-1)
  obtain ⟨P, hs', ht', hd'⟩ := Mask.exists_both s id t id
  have hdim : (1:ℝ) ≤ P.dim := by
    rw [Fintype.card_fin] at hd'
    norm_num at hs ht
    exact_mod_cast (show 1 ≤ P.dim by omega)
  have key := (Complex.re_le_norm _).trans (P.peek_bound (A := A - B) h)
  rw [map_sub, Complex.sub_re, Fintype.card_fin] at key
  by_cases hn : median A - median B ≤ 0
  · refine hn.trans ((norm_nonneg (P.peek (A - B))).trans ?_)
    simpa only [Fintype.card_fin] using P.peek_bound (A := A - B) h
  calc
    _ ≤ P.dim * (median A - median B) := le_mul_of_one_le_left (le_of_not_ge hn) hdim
    _ ≤ _ := by linarith [ha P hs', hb P ht']

theorem median_lip {A B : Mat (Fin d)} {e : ℝ}
    (h : ∀ i j, ‖A i j - B i j‖ ≤ e) :
    |median A - median B| ≤ d ^ 2 * e :=
  abs_sub_le_iff.mpr ⟨median_sub h, median_sub fun i j => by rw [norm_sub_rev]; exact h i j⟩

/-- Robust to a controlled number of arbitrary columns, and small errors
tested on masks. -/
theorem median_control {α : Type*} (hd : 0 < d) (K : Finset α) (col : α → Fin d → ℂ)
    (hk : (K.card : ℝ) ≤ d / 4) (A : Mat (Fin d)) (q Err : ℝ)
    (test : ∀ P : Mask (Fin d), (∀ a ∈ K, P.kills (col a)) →
      |(P.peek (A - (q : ℂ) • 1)).re| ≤ d * Err) :
    |median A - q| ≤ 4 * Err := by
  let g : ℝ := if q ≤ median A then 1 else -1
  obtain ⟨s, hs, ha⟩ := blockers hd A g
  obtain ⟨P, hs', hk', hd'⟩ := Mask.exists_both s id K col
  have hdim : (d : ℝ)/4 ≤ P.dim := by
    have hs2 : 2*(s.card : ℝ) ≤ d := by
      exact_mod_cast (show 2*s.card ≤ d by split_ifs at hs <;> omega)
    rw [Fintype.card_fin] at hd'
    have : (d : ℝ) ≤ P.dim + ((s.card : ℝ) + K.card) := by exact_mod_cast hd'
    linarith
  have hm := ha P hs'
  have ht := test P hk'
  rw [map_sub, map_smul, P.peek_one, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.natCast_re] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (d : ℝ) / 4 by positivity)
  refine (mul_le_mul_of_nonneg_right hdim (abs_nonneg _)).trans ?_
  unfold g at hm
  split_ifs at hm with h
  · rw [abs_of_nonneg (by linarith)]
    linarith [(abs_le.mp ht).2]
  · rw [abs_of_nonpos (by linarith)]
    linarith [(abs_le.mp ht).1]

theorem median_zero : median (0 : Mat (Fin d)) = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp [median]
  simpa using median_control hd (∅ : Finset Unit) 0 (by simp; positivity) 0 0 0 (by simp)

theorem median_bound {A : Mat (Fin d)} {e : ℝ} (h : ∀ i j, ‖A i j‖ ≤ e) :
    |median A| ≤ d ^ 2 * e := by
  simpa [median_zero] using median_lip (A:=A) (B:=0) (e:=e) (by simpa)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel
