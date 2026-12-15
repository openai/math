module
public import Mathlib.RingTheory.Int.Basic
import OAI.NumberTheory.Beal.Pair.FifthDescent
import OAI.NumberTheory.Beal.Pair.FifthSplit
import OAI.NumberTheory.Beal.Pair.Divisibility
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Pair.Fifth

private lemma div_le {p n : ℤ} (hn : n ≠ 0) (hd : p ∣ n) : p.natAbs ≤ n.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd)

public theorem lower {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hp : IsCoprime x y) (he : x^5+y^5 = z^3) :
    6954^3 ≤ x.natAbs + y.natAbs := by
  obtain ⟨b, d, u, hd, hu, h⟩ := descent hp he
  have hb : b ≠ 0 := by
    rintro rfl
    have hs : x+y = 0 := by simpa using h.sum
    apply pow_ne_zero 3 hz
    rw [← he, show y = -x by omega]
    ring
  have big (bb : 6954 ≤ b.natAbs) : 6954^3 ≤ x.natAbs + y.natAbs := by
    apply le_trans (Nat.pow_le_pow_left bb 3)
    refine le_trans ?_ (Int.natAbs_add_le x y)
    rw [h.sum, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
  rcases show d = 0 ∨ d = 1 by omega with rfl|rfl <;>
    rcases show u = 0 ∨ u = 1 ∨ u = 2 by omega with rfl|rfl|rfl
  · by_contra small
    have hxy := div_le (mul_ne_zero hx hy) (split00 h)
    rw [Int.natAbs_mul] at hxy
    have xle : x.natAbs ≤ 6954^3 := by omega
    have yle : y.natAbs ≤ 6954^3 := by omega
    exact (lt_irrefl _) ((hxy.trans (Nat.mul_le_mul xle yle)).trans_lt (by decide))
  · obtain ⟨h2, h3, h19⟩ := other01 h
    have hdvd : 2*3*19*61 ∣ b :=
      IsCoprime.mul_dvd (by decide)
        (IsCoprime.mul_dvd (by decide) (IsCoprime.mul_dvd (by decide) h2 h3) h19)
        (split01 h)
    exact big (div_le hb hdvd)
  · exact (split02 h).elim
  · exact big (le_trans (by decide) (div_le hb (split10 h)))
  · exact (other11 h).elim
  · exact (split12 h).elim

end OAI.NumberTheory.Beal.Pair.Fifth
