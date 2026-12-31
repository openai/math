module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Canopy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Hull

/-!
# Canopy markings closed under hull on valid domains
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

open BLine

variable [LMS.RevalueAPI.{0}] [HullAPI] {B : Base} {m : Marking B} {p : Nat.Primes}

theorem CanopyAt.hull_le (h : m.CanopyAt p) (e : (B.prime p).Eval) {S : Study (Tilt p (Cp p))} {U}
    (hU : S.Domain U) :
    hull m p e S U ≤ m p e S U :=
  (h e hU).2 (HullAPI.jointAt h.joint e hU) (le_hull m p e S U)

theorem Canopy.hull_le (h : m.Canopy) (e : (B.prime p).Eval) {S : Study (Tilt p (Cp p))} {U}
    (hU : S.Domain U) :
    hull m p e S U ≤ m p e S U :=
  (h p).hull_le e hU

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
