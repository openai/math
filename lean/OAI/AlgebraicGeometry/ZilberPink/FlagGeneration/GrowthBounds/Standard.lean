module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.StandardInt
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Magnitude

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

/-!
# Standard bills

Fixed tickets take standard widths to standard costs.
Entries of low cost (standard allowance) in rational matrices are
actual rationals.

Credits as GrowthBounds and Nonstandard.
-/

open Nonstandard

lemma GrowthTerm.std (t : GrowthTerm) : ∀ᵂ M, ∀ {m : ★ℕ}, Standard m → Standard ☆(t.eval m) := by
  induction t with
  | base =>
    eventually M =>
    intro _ h
    apply h.of_le
    transfer
    simp [eval]
  | const n =>
    eventually M =>
    intro _ _
    apply (‡(standard_fixed n)).of_le
    transfer
    simp [eval]
  | join _ _ a b =>
    eventually M =>
    intro m h
    apply ((‡a h).max (‡b h)).of_le
    transfer
    simp [eval]
  | rise =>
    eventually M =>
    intro m h
    have l := h.add (standard_ofNat 2)
    apply (‡standard_pow l l).of_le
    transfer
    simp [eval]
  | chain _ _ a b =>
    eventually M =>
    intro m h
    apply (‡a (‡b h)).of_le
    transfer
    simp [eval]
  | repeatUp s ih =>
    let f (n) := max n (s.eval n)
    eventually M =>
    intro m h
    have g (k : ★ℕ) (hk : Standard k) : Standard ☆(f^[k] m) := by
      refine Standard.induction ?_ ?_ hk
      · apply h.of_le
        transfer
        simp
      · intro k _ g
        apply (g.max (‡ih g)).of_le
        transfer
        exact (Function.iterate_succ_apply' f k m).le
    apply (g m h).of_le
    transfer
    rw [eval]

lemma standard_int : ∀ᵂ M, ∀ {d : ★ℕ} {x : ★ℤ}, Standard d → ☆(x.natAbs ≤ d) →
    ∃ z : ℤ, (z : ★ℤ) = x := by
  eventually M =>
  rintro d x ⟨k,rfl⟩ h
  have l : |x| ≤ (k : ★ℤ) := by
    transfer [h]
    simpa [abs_eq_max_neg] using Int.ofNat_le.mpr h
  exact (standard_int_of_abs_le l).imp fun _ => Eq.symm

lemma HeightBound.standard_rat : ∀ᵂ M, ∀ {d : ★ℕ} {x : ★ℚ}, Standard d →
    ☆(HeightBound.withinBound .two d x) → ∃ q : ℚ, (q : ★ℚ) = x := by
  eventually M =>
  intro d x hd h
  obtain ⟨z,hz⟩ := ‡standard_int (x:=☆(x.num)) hd (by transfer [h]; exact h.1)
  obtain ⟨k,hk⟩ := hd.of_le (x:=☆(x.den)) (by transfer [h]; exact h.2)
  use (z : ℚ) / k
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  transfer [hz,hk]
  simp only [Int.cast_id, Nat.cast_id] at hz hk
  rw [hz,hk]
  exact Rat.num_div_den _
