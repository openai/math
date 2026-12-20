module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Exact

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C13

variable {C : Stage} {ι : Type*} {M : ι → C.Obj} {f : ι → ι}

/-- If the transition decrement would be charged repeatedly while cost stays bounded,
it isn't positive. -/
private theorem decr_nonpos (d bound : ℝ) (g : ℕ → ℝ)
    (h : ∀ j, d ≤ g (j+1) - g j)
    (hg : ∀ j, g j ≤ bound) :
    d ≤ 0 := by
  have hg' (j : ℕ) : ↑j * d ≤ g j - g 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add ih (h j)).trans_eq (by abel)
  by_contra! hd
  obtain ⟨j, hj⟩ := exists_nat_gt ((bound - g 0) / d)
  exact ((div_lt_iff₀ hd).mp hj).not_ge ((hg' j).trans (sub_le_sub_right (hg j) _))

public theorem ladder_gap_le (s t : ∀ i, M i ⟶ₒ M (f i))
    (hst : ∀ i x, t (f i) (s i x) = s (f i) (t i x))
    (X : ∀ i, (M i).Cut)
    (hX : ∀ i x, x ∈ X i ↔ s i x ∈ X (f i) ∧ t i x ∈ X (f i))
    (i : ι) (Y : (M i).Cut) (Y' : (M (f i)).Cut)
    (hY : ∀ x, x ∈ Y → s i x ∈ Y' ∧ t i x ∈ Y') :
    gap Y (X i) ≤ gap Y' (X (f i)) := by
  -- K_j is the kernel of s^j modulo X.
  let K : ℕ → ∀ i, (M i).Cut :=
    Nat.rec X (fun _ K' i => (s i).comap (K' (f i)))
  have left (j : ℕ) (i : ι) : X i ≤ K j i := by
    induction j generalizing i with
    | zero => exact le_rfl
    | succ j ih =>
      intro x hx
      exact ih _ ((hX i x).mp hx).1
  have along (j : ℕ) (i : ι) : K j i ≤ (t i).comap (K j (f i)) := by
    induction j generalizing i with
    | zero => intro x hx; exact ((hX i x).mp hx).2
    | succ j ih =>
      intro x hx
      change s (f i) (t i x) ∈ K j (f (f i))
      rw [← hst]
      exact ih (f i) (x := s i x) hx
  -- t injective mod X on K_j.
  have inj (j : ℕ) (i : ι) : K j i ⊓ (t i).comap (X (f i)) = X i := by
    refine le_antisymm ?_ (le_inf (left j i) (along 0 i))
    induction j generalizing i with
    | zero => exact inf_le_left
    | succ j ih =>
      rintro x ⟨hx, ht⟩
      apply (hX i x).mpr
      refine ⟨ih (f i) ⟨hx, ?_⟩, ht⟩
      change t (f i) (s i x) ∈ X (f (f i))
      rw [hst]
      exact ((hX _ _).mp ht).1
  rw [← sub_nonpos]
  refine decr_nonpos _ (M i).vol (fun j => len (Y ⊓ K j i))
    (fun j => ?_) (fun j => Cut.len_le_vol _)
  -- s carries the quotient (with a lag on j).
  have hs :
      gap Y (K (j+1) i) ≤ gap Y' (K j (f i)) := by
    calc _ = gap ((s i).map Y) (K j (f i)) := (Hom.gap_map ..).symm
         _ ≤ _ := gap_mono_left (Hom.map_le.mpr (by
             intro x hx; exact (hY x hx).1)) _
  -- t carries the kernel.
  have ht :
      gap (Y ⊓ K j i) ((t i).comap (X (f i))) ≤
        gap (Y' ⊓ K j (f i)) (X (f i)) := by
    rw [← Hom.gap_map]
    refine gap_mono_left (Hom.map_le.mpr ?_) _
    rintro x ⟨hx, hk⟩
    exact ⟨(hY x hx).2, along j i hk⟩
  rw [gap_eq, inf_assoc, inj, gap_eq, inf_assoc, inf_eq_right.mpr (left ..)] at ht
  rw [gap_eq, gap_eq] at hs ⊢
  linarith only [ht, hs]

end OAI.NumberTheory.BSD.C13
