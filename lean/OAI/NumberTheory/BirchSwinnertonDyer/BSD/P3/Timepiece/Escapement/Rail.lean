module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Boards

/-!
# Rails of exponents
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement Cast Ramp P2 BSDSpec.Timepiece.Comb

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ} [R.World]

private theorem max_div_right {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    max a b / k = max (a / k) (b / k) :=
  Monotone.map_max (f := fun x => x / k) (by intro x y h; dsimp; gcongr)

namespace Drama

variable (A : Drama R z c p n) (i : Axis z) (X : Fob p)

def rail : Rail (End (W R c n)) where
  scale := X.kappa R
  pos := X.kappa_pos R
  high j a := A.high i (X.wet R) j (a / X.kappa R)
  high_mul j a b := by rw [A.high_mul, max_div_right (X.kappa_pos R)]
  high_start j := by rw [mul_div_cancel_right₀ _ (X.kappa_pos R).ne', A.high_start]
  high_stop j := by rw [mul_div_cancel_right₀ _ (X.kappa_pos R).ne', A.high_stop]

theorem rail_high (j : ℤ) (a : ℝ) :
    (A.rail i X).high j a = A.high i (X.wet R) j (a / X.kappa R) := rfl

theorem rail_part (j : ℤ) (a b : ℝ) :
    (A.rail i X).part j a b =
      A.part i (X.wet R) j (a / X.kappa R) (b / X.kappa R) := by
  rw [Rail.part, rail_high, rail_high, part, max_div_right (X.kappa_pos R)]

theorem part_halves {T : Subring (End (W R c n))} {w : Wet R p}
    (h : ∀ f, A.play i w f ∈ T) {m : ℤ} {a b : ℝ}
    (ha : m ≤ a) (hab : a ≤ b) (hb : b ≤ (m : ℝ) + 1) :
    ∃ s ∈ T, ∃ t ∈ T, s * t = A.part i w m a ((a + b) / 2) ∧
      t * s = A.part i w m ((a + b) / 2) b := by
  let u : Seg := ⟨a, (a + b) / 2, by linarith⟩
  let v : Seg := ⟨(a + b) / 2, b, by linarith⟩
  have hu : Within u (cell m) := ⟨ha, v.le.trans hb⟩
  have hv : Within v (cell m) := ⟨ha.trans u.le, hb⟩
  obtain ⟨f, g, fg, gf⟩ := band_binary (C := Cinema R) hu hv (by dsimp [Seg.w, u, v]; ring)
  exact ⟨_, h f, _, h g,
    by rw [← map_mul, fg, play_band],
    by rw [← map_mul, gf, play_band]⟩

theorem rail_binary {T : Subring (End (W R c n))}
    (h : ∀ f, A.play i (X.wet R) f ∈ T) : (A.rail i X).Binary T := by
  intro m k j hj a b
  dsimp only
  rw [rail_part, rail_part,
    show (a + b) / 2 / X.kappa R = (a / X.kappa R + b / X.kappa R) / 2 by ring]
  have cancel (x : ℝ) : (A.rail i X).scale * x / X.kappa R = x :=
    mul_div_cancel_left₀ x (X.kappa_pos R).ne'
  apply A.part_halves i h <;> simp only [a, b, cancel, le_add_iff_nonneg_right,
    add_le_add_iff_left]
  · positivity
  · gcongr
    simp
  · exact (div_le_one (by positivity)).mpr (by exact_mod_cast hj)

end Drama
end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
