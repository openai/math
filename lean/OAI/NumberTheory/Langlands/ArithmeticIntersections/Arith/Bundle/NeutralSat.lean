module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralObj.NeutralLattice

/-!
# Saturation for neutral cuts

In particular commutes with binary joins (unlike the general case).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} {A B : R.Bundle} {X Y : A.Cut}

theorem Clear.asRat (hx : A.Clear X) : A.Rational X :=
  d_ne_bot.mp ((show A.d X = 0 from hx).symm ▸ EReal.zero_ne_bot)

theorem Rational.rk_at_sat (hx : A.Rational X) : R.rk (A.sat X).obj = R.rank X.obj := by
  rw [← A.rank_fiber, hx.fiber_sat]

theorem Clear.sat_neutral (hx : A.Clear X) (ha : A.Neutral) :
    NeutralObj (A.sat X).obj :=
  ha.obj.sub _ (EReal.coe_eq_zero.mp (hx.asRat.d_eq.symm.trans hx))

theorem Neutral.isSat_of_neutral (ha : A.Neutral) {U : Sb A.obj}
    (hn : NeutralObj U.obj) (hf : A.fiber U = X) :
    A.IsSat X U :=
  ⟨hf, (ha.obj.quot _ hn.deg).isBundle⟩

theorem Neutral.clear_of_neutral (ha : A.Neutral) {U : Sb A.obj}
    (hn : NeutralObj U.obj) (hf : A.fiber U = X) :
    A.Clear X := by
  rw [Clear, (ha.isSat_of_neutral hn hf).d_eq, hn.deg, EReal.coe_zero]

theorem Clear.sat_sup_clear (hx : A.Clear X) (hy : A.Clear Y) (ha : A.Neutral) :
    A.sat (X ⊔ Y) = A.sat X ⊔ A.sat Y :=
  (ha.isSat_of_neutral ((hx.sat_neutral ha).sup (hy.sat_neutral ha) ha.obj)
    (by rw [fiber_sup, hx.asRat.fiber_sat, hy.asRat.fiber_sat])).sat_eq

theorem Clear.sat_push_clear (hx : A.Clear X) (ha : A.Neutral) (hb : B.Neutral)
    (f : Mor A.obj B.obj) :
    B.sat ((A.map B f).push X) = f.push (A.sat X) :=
  (hb.isSat_of_neutral ((hx.sat_neutral ha).push hb.obj f)
    (by rw [A.fiber_push, hx.asRat.fiber_sat])).sat_eq

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
