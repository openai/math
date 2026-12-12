module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Standard
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.LimitedBounds

/-!
# Limited naturals and integers
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

private theorem discrete_aux {R : Type} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    (disc : ∀ x y : R, x < y ↔ x + 1 ≤ y)
    {x : R} {n : ℕ} (hx : 0 ≤ x) (hle : x ≤ n) : ∃ k : ℕ, x = k := by
  induction n with
  | zero => exact ⟨0, le_antisymm hle (by simpa)⟩
  | succ n ih =>
    rcases hle.eq_or_lt with h | h
    · exact ⟨_,h⟩
    · rw [Nat.cast_succ, disc, add_le_add_iff_right] at h
      exact ih h

open NumFacts

variable [M : World] [Arith M] {x : ★ ℕ} {z : ★ ℤ}

theorem standard_nat_of_le {n : ℕ} (h : x ≤ n) : ∃ k : ℕ, x = k :=
  let ⟨k,hk⟩ := (standard_natCast n).of_le h
  ⟨k,hk.symm⟩

theorem standard_nat_of_lt {n : ℕ} (h : x < n) : ∃ k : ℕ, x = k :=
  standard_nat_of_le h.le

theorem standard_int_of_abs_le {n : ℕ} (h : |z| ≤ n) : ∃ k : ℤ, z = k := by
  obtain ⟨k,hk⟩ := discrete_aux discZ (abs_nonneg z) h
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz] at hk
    exact ⟨k, by simpa⟩
  · rw [abs_of_nonpos hz] at hk
    exact ⟨-k, by rw [Int.cast_neg, Int.cast_natCast, ← hk, neg_neg]⟩

theorem Limited.standard_nat (h : Limited x) : ∃ k : ℕ, x = k := by
  obtain ⟨n,hn⟩ := h.exists_nat_gt
  refine standard_nat_of_lt (n := n) (monoNR.lt_iff_lt.mp ?_)
  simpa only [coeNR, map_natCast] using hn

theorem Limited.standard_int (h : Limited z) : ∃ k : ℤ, z = k := by
  obtain ⟨n,hn⟩ := h
  refine standard_int_of_abs_le (n := n) (monoZR.le_iff_le.mp ?_)
  let f : ★ ℤ →+*o ★ ℝ := { algebraMap _ _ with monotone' := monoZR.monotone }
  change f |z| ≤ f n
  rw [map_abs, map_natCast]
  exact hn

theorem limited_nat : Limited x ↔ ∃ k : ℕ, x = k :=
  ⟨Limited.standard_nat, by rintro ⟨_,rfl⟩; simp [coeNR]⟩

theorem limited_int : Limited z ↔ ∃ k : ℤ, z = k :=
  ⟨Limited.standard_int, by rintro ⟨_,rfl⟩; simp [coeZR]⟩

theorem standard_iff_limited : Standard x ↔ Limited x := by
  rw [limited_nat, Standard]
  exact exists_congr fun _ => eq_comm

alias ⟨Standard.limited, Limited.standard⟩ := standard_iff_limited

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
