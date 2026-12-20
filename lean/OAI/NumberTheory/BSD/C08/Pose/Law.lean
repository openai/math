module

public import OAI.NumberTheory.BSD.C08.Pose.Price
public import OAI.NumberTheory.BSD.C03.Slope.Defs

/-!
# Calls across a pose

All intermediate interval values are preserved. We give a direct
call proof; the left endpoint needs to be good, since the relative
degree subtracts its real-valued price.
-/

public section
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Bundle.Pose

variable {A : AC} {B X : A.Bundle} (P : B.Pose X)

theorem callBetween_pre {U} (h : X.Good U) (V) :
    B.D.callBetween (P.pre U) (P.pre V) = X.D.callBetween U V := by
  funext s
  have val (T) (t : X.Good T) :
      B.price (P.pre T) - B.price (P.pre U) - s * (len (P.pre T) - len (P.pre U)) =
        X.price T - X.price U - s * (len T - len U) := by
    rw [price_pre P t, price_pre P h, len_pre, len_pre,
        add_sub_add_left_eq_sub, add_sub_add_right_eq_sub]
  rw [Degree.callBetween, Degree.callBetween, reg_D, reg_D, d_D, d_D]
  apply congrArg sSup
  apply Set.Subset.antisymm
  · rintro _ ⟨S,⟨g,lo,hi⟩,rfl⟩
    obtain ⟨T,rfl⟩ : ∃ T, P.pre T = S :=
      ⟨_, P.pre_part_of_le ((P.le_pre _).trans lo) (hi.trans (P.pre_le _))⟩
    rw [good_pre] at g
    exact ⟨T, ⟨g, P.pre_le_pre.mp lo, P.pre_le_pre.mp hi⟩, (val T g).symm⟩
  · rintro _ ⟨T,⟨g,lo,hi⟩,rfl⟩
    exact ⟨P.pre T, ⟨(P.good_pre _).mpr g, P.pre_mono lo, P.pre_mono hi⟩, val T g⟩

theorem callBetween_lo_pre (U) :
    B.D.callBetween P.lo (P.pre U) = X.D.callOn U :=
  P.callBetween_pre X.good_bot U

theorem callBetween_lo_hi : B.D.callBetween P.lo P.hi = X.call :=
  P.callBetween_lo_pre ⊤

theorem lawBetween_pre {U} (h : X.Good U) (V) :
    B.D.lawBetween (P.pre U) (P.pre V) = X.D.lawBetween U V :=
  B.D.lawBetween_congr (P.callBetween_pre h V)

theorem lawBetween_lo_pre (U) :
    B.D.lawBetween P.lo (P.pre U) = X.D.lawOn U :=
  P.lawBetween_pre X.good_bot U

theorem lawBetween_lo_hi : B.D.lawBetween P.lo P.hi = X.law :=
  P.lawBetween_lo_pre ⊤

end OAI.NumberTheory.BSD.AC.Bundle.Pose
