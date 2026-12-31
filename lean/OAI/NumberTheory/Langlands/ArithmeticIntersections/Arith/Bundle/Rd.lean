module

public import OAI.NumberTheory.Langlands.SatTensor
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Exchange

/-!
# Real degree on rational cuts; equality in exchange

Real version of the exchange inequality and supermodularity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} {A B : R.Bundle} {X : A.Cut} {Y : B.Cut}

def rd (A : R.Bundle) (X : A.Cut) : ℝ := (A.d X).toReal

theorem rd_top : A.rd ⊤ = A.deg := by rw [rd, d_top, EReal.toReal_coe]

theorem rd_bot : A.rd ⊥ = 0 := by rw [rd, d_bot, EReal.toReal_zero]

namespace Rational

theorem coe_rd (hx : A.Rational X) : (A.rd X : EReal) = A.d X := by
  rw [rd, hx.d_eq, EReal.toReal_coe]

theorem rd_eq (hx : A.Rational X) : A.rd X = R.deg (A.sat X).obj := by
  rw [rd, hx.d_eq, EReal.toReal_coe]

theorem left_cyl (hy : B.Rational Y) (A : R.Bundle) :
    (A.tensor B).Rational ((tLeft A.gen).sub Y) := by
  rw [← Sb.top_tensor]
  exact A.rational_top.tensor hy

theorem rd_tensor (hx : A.Rational X) (hy : B.Rational Y) :
    (A.tensor B).rd (X.tensor Y) = A.rd X * rk Y + B.rd Y * rk X := by
  apply EReal.coe_eq_coe_iff.mp
  rw [(hx.tensor hy).coe_rd, EReal.coe_add, EReal.coe_mul, EReal.coe_mul, hx.coe_rd, hy.coe_rd]
  exact d_tensor hx hy

theorem rd_left_cyl (hy : B.Rational Y) (A : R.Bundle) :
    (A.tensor B).rd ((tLeft A.gen).sub Y) = A.deg * rk Y + B.rd Y * A.rank := by
  rw [← Sb.top_tensor, A.rational_top.rd_tensor hy, rd_top, Sb.rk_top]
  rfl

theorem rd_exchange (hx : A.Rational X) (hy : B.Rational Y) (f : Mor A.obj B.obj) :
    A.rd X + B.rd Y ≤ B.rd ((A.map B f).push X ⊔ Y) + A.rd (X ⊓ (A.map B f).pull Y) := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, hx.coe_rd, hy.coe_rd,
    ((hx.push B f).sup hy).coe_rd, (hx.inf (hy.pull A f)).coe_rd]
  exact Integral.exchange ⟨_,rfl⟩ _ _

theorem sat_exchange (hx : A.Rational X) (hy : B.Rational Y) (f : Mor A.obj B.obj)
    (h : B.rd ((A.map B f).push X ⊔ Y) + A.rd (X ⊓ (A.map B f).pull Y) ≤ A.rd X + B.rd Y) :
    f.push (A.sat X) ⊔ B.sat Y = B.sat ((A.map B f).push X ⊔ Y) := by
  apply eq_sat_of_d_le
  · rw [B.fiber_sup, A.fiber_push B, hx.fiber_sat, hy.fiber_sat]
  rw [← ((hx.push B f).sup hy).coe_rd, EReal.coe_le_coe_iff]
  rw [(hx.inf (hy.pull A f)).rd_eq, hx.sat_inf (hy.pull A f), hy.sat_pull,
    hx.rd_eq, hy.rd_eq, ← R.deg_exchange f] at h
  exact (add_le_add_iff_right _).mp h

variable {Z : A.Cut}

theorem rd_super (hx : A.Rational X) (hz : A.Rational Z) :
    A.rd X + A.rd Z ≤ A.rd (X ⊔ Z) + A.rd (X ⊓ Z) := by
  simpa only [Bundle.map_aid, Mor.aid_pull, Mor.aid_push] using hx.rd_exchange hz (aid _)

theorem sat_sup_of_rd_le (hx : A.Rational X) (hz : A.Rational Z)
    (h : A.rd (X ⊔ Z) + A.rd (X ⊓ Z) ≤ A.rd X + A.rd Z) :
    A.sat X ⊔ A.sat Z = A.sat (X ⊔ Z) := by
  have k := hx.sat_exchange hz (aid _)
  simp only [Bundle.map_aid, Mor.aid_pull, Mor.aid_push] at k
  exact k h

end Rational

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
