module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Digit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Station
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Boost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.ThermalAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Grade

/-!
Deep-digit tests.

* Amplification: distance to step at an earlier seam.
* Residue: significant length just below seam zero.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
open Labels _root_.Filter Filter Info

theorem boost (S : World) (α : Type) [Fintype α] (d N : ℕ) :
    ∀ᶠ n in atTop, ∀ x : S.Sky (Labels (window α n)), x.Lower 0 →
      Nat.card α * (N / ((N:ℝ)+1) * (Real.log S.k - Real.log (d+1))) ≤
        (dist x (S.stepBand .unit (window α n) (-d)) +
          2 * (N * ∑ i, (x.test (fun a => frac _ a i) + 9 + 24)))^2 +
        Nat.card α * (N * Real.log 2) :=
  boost_bound S (fun _ _ _ _ _ _ _ hx => hx.smooth_special) α d N

variable {S : World} {α : Type} [Fintype α]


private theorem residue (D : DigitCut α) (x : S.Sky (Labels D.band))
    {c : ℝ} (h : x.Rings D.left D.key c) :
    bits (Labels D.digit) - √(bits (Labels D.digit))*c ≤ (x.restrict D.digit).len := by
  rw [restrict_eq D.below D.above, len_head, ← neg_le_neg_iff, neg_neg, neg_sub,
    sub_eq_add_neg, add_comm]
  exact (h_tail_le_flow _ _ _ zero_le_one).trans (h.h_flow D.e le_rfl)

theorem Lower.residue {p n : ℕ} (hp : S.k = 2^p) (hn : p ≤ n)
    {x : S.Sky (Labels (window α n))} (hx : x.Lower 0) :
    Nat.card α * Real.log S.k - √(Nat.card α * Real.log S.k) *
      (16 * ∑ i, (x.test (fun a => frac _ a i) + 9)) ≤
      (x.restrict (fun _ => ⟨-(p:ℤ),0,by omega⟩)).len := by
  let D : DigitCut α := ⟨0, fun _ => p, n, fun _ => by simpa⟩
  have hd := Sky.residue D x (D.left_rings hx rfl (fun _ => hp.ge))
  simp only [DigitCut.weight, ← Finset.mul_sum, D.bits_eq] at hd
  rw [hp]
  have : D.digit = fun _ => ⟨-(p:ℤ),0,by omega⟩ := by funext; simp [D,DigitCut.digit]
  refine le_trans ?_ (congrArg (fun b => (x.restrict b).len) this).le
  rw [show (16:ℝ)=2*8 by norm_num]
  simpa only [D, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
    Nat.card_eq_fintype_card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
