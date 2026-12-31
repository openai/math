module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Color

/-! # Binomial expansion for actors -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

/-- Auxiliary fee in binomial expansion. -/
def drip (f g : Film) := max (rate f) (rate g) + 1

theorem drip_nonneg (f g) : 0 ≤ drip f g :=
  add_nonneg ((rate_nonneg _).trans (le_max_left ..)) zero_le_one

variable (D : Desk) (i : ℕ) {f g : Film} {r ε : ℝ}

/-- Binomial expansion of T(f+g,r).
No limit required at this stage: finite decomposition on arbitrarily fine stencil. -/
theorem spray (hf : Integral f) (hg : Integral g) (hr : 0 ≤ r) (hε : 0 < ε)
    (L : AddSubgroup D.R)
    (step : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c=r → c ≤ ε →
      ∀ w, D.Ok w (c • (D.dress i f ⊔ D.dress i g) + (r * drip f g) • D.H i) →
      D.T i f a * D.T i g b * w ∈ L) :
    D.T i (f+g) r ∈ L := by
  rcases hr.eq_or_lt with rfl|hr
  · simpa only [D.T_zero i (hf.add hg),D.T_zero i hf,D.T_zero i hg,mul_one] using
      step 0 0 0 le_rfl le_rfl le_rfl (by ring) hε.le 1 (by simpa using D.ok_one)
  obtain ⟨n,hn⟩ := exists_nat_gt (r*2/ε)
  have hnp : 0 < n := Nat.cast_pos.mp ((by positivity : 0 ≤ r*2/ε).trans_lt hn)
  have hc := (div_lt_iff₀ hε).mp hn
  obtain ⟨z,hz,e⟩ := (D.ink i).split f g hf hg r hr n hnp
  change D.T i (f+g) r = _ at e
  rw [e]
  refine L.sum_mem (fun j _ => step _ _ (r * gap n)
    (mul_nonneg hr.le (Rat.cast_nonneg.mpr (front_nonneg j)))
    (mul_nonneg hr.le (Rat.cast_nonneg.mpr (back_nonneg j)))
    (mul_nonneg hr.le (Rat.cast_nonneg.mpr (gap_pos n).le)) ?_ ?_ _ ?_)
  · rw [← mul_add, ← mul_add, ← Rat.cast_add, ← Rat.cast_add,whole,Rat.cast_one,mul_one]
  · rw [gap]; push_cast
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  · have hw : D.Ok (z j)
        (r • Bills.up D.pin i (drip f g) ((gap n : ℝ) • (widthVec f ⊔ widthVec g))) := hz j
    rwa [D.up_eq,D.stripe_smul,D.stripe_sup,smul_add,smul_smul,smul_smul] at hw

/-- Right multiply before testing. -/
def times (L : AddSubgroup D.R) (v : D.R) : AddSubgroup D.R :=
  L.comap ⟨⟨(·*v),zero_mul _⟩,fun _ _ => add_mul ..⟩

theorem spray_mul (hf : Integral f) (hg : Integral g) (hr : 0 ≤ r) (hε : 0 < ε)
    {v : D.R} {L : AddSubgroup D.R}
    (step : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c=r → c ≤ ε →
      ∀ w, D.Ok w (c • (D.dress i f ⊔ D.dress i g) + (r * drip f g) • D.H i) →
      D.T i f a * D.T i g b * w * v ∈ L) :
    D.T i (f+g) r * v ∈ L :=
  D.spray i hf hg hr hε (D.times L v) step

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
