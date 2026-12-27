module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Durations
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mooring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Cuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegXi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.NatDuration

/-!
# Horizontal legs on the coefficient sensor

Along the formal window, increasing by leg `l` is the same as multiplying
by its cyclotomic equation, up to a homogeneous unit. Also any restriction
to that leg already lives on a sufficiently thick pin.
-/


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

open LegTwist

theorem reg_leg (x : Wrd I) (i : I) (l : Cut Leg) :
    QSlot.Reg (S.X x) (legCut i l) := by
  exact S.horizontal_reg x i l

theorem killed_leg (i : I) (l : Cut Leg) {k : ℕ}
    (h : Leg.xiA p S.n l ∣ S.per.z ^ k) :
    S.Killed [legCut i l] (k • S.net.c i) := by
  exact fun x => S.horizontal_killed x i l h

theorem moored_leg (i : I) (l : Cut Leg) :
    S.Moored [legCut i l] i := by
  obtain ⟨k,h⟩ := Leg.xiA_cofinal p S.n l.property
  exact (S.killed_leg i l h).flood_net.moored

variable (x : Wrd I) (i : I)

theorem xi_duration (l : Cut Leg)
    (r : Obj S.P ⥤ AddCommGrpCat) [Limits.PreservesFiniteLimits r]
    [Limits.PreservesFiniteColimits r] [r.Additive] :
    (((S.sky x).test r).w i).Duration (Leg.xiA p S.n l) (legCut i l) := by
  exact S.horizontal_duration x i l r

variable {ps : List (Cut (STw p I))}

theorem xi_duration_slot (l : Cut Leg)
    (h : QSlot.Live (S.X x) [S.net.c i] ps) :
    NatDuration
      (TowerEnd.slot ps h ((S.sky x).op i (Leg.xiA p S.n l)))
      (legCut i l) := by
  exact S.horizontal_slot x i l h

variable (l j : Cut Leg)

/-- Invert the leg increase on another leg, at the cost of an integer,
provided the corresponding Bezout identity holds. -/
theorem leg_reverse (hj : QSlot.Killed (S.slot x ps) (legCut i j)) {n : ℕ}
    (h : ∃ a b, a * Leg.xiA p S.n l + b * Leg.xiA p S.n j = n) :
    ∃ r : Sat (S.slot x ps) (S.slot x ps) (-(legCut i l).val),
      r.relax (neg_nonpos.mpr (legCut i l).property) = n • Sat.id _ := by
  have h' : QSlot.Restr (S.X x) [legCut i j] ps := by
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact hj
  have hl := ((S.moored_leg i j).live x).res h'
  exact NatDuration.reverse_bezout ((TowerEnd.slot ps hl).comp ((S.sky x).op i))
    (S.xi_duration_slot x i l hl) (S.xi_duration_slot x i j hl) hj h

theorem leg_reverse_increase (hj : QSlot.Killed (S.slot x ps) (legCut i j)) {n : ℕ}
    (h : ∃ a b, a * Leg.xiA p S.n l + b * Leg.xiA p S.n j = n) :
    ∃ r, QSlot.increase (S.slot x ps) (legCut i l) ≫ r = n • 𝟙 _ ∧
      r ≫ QSlot.increase (S.slot x ps) (legCut i l) = n • 𝟙 _ :=
  (S.leg_reverse x i l j hj h).elim fun _ => Sat.exists_mul_increase

theorem isIso_leg (hj : QSlot.Killed (S.slot x ps) (legCut i j))
    (h : IsCoprime (Leg.xiA p S.n l) (Leg.xiA p S.n j)) :
    IsIso (QSlot.increase (S.slot x ps) (legCut i l)) := by
  obtain ⟨r,h1,h2⟩ := S.leg_reverse_increase x i l j hj (n := 1)
    (by rw [Nat.cast_one]; exact h)
  exact ⟨r, h1.trans (one_smul ..), h2.trans (one_smul ..)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
