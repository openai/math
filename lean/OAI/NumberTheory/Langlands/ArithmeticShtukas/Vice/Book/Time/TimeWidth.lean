module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WidthRatio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Book

/-!
# Width comparison on vertical trajectories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace Vice.Book.Time

variable {n : ℕ} {s : Stage n} {Ang : Type} {P : Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {B : Book s Ang P J} {x : s.Packet} {Ω : UFrame Ang} {b : U.Branch V}
variable {d e : I → Multiplier} {w W : J → Multiplier}
variable (t : B.Time x Ω b d w) (u : B.Time x Ω b e W)
include t u

lemma mono (h : d ≤ e) : w ≤ W := by
  intro j
  change (w j).val ≤ (W j).val
  rw [t.width, u.width]
  exact mul_le_mul_of_nonneg_left (h _) (B.t j).2.le

lemma widthRatio {r : ℝ} (h : WidthRatio d e r) :
    WidthRatio w W r where
  pos := h.pos
  le_one := h.le_one
  eq j := by rw [t.width, u.width, h.eq, mul_left_comm]

end Vice.Book.Time

end OAI.NumberTheory.Langlands.ArithmeticShtukas
