module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Script
public import OAI.NumberTheory.Langlands.Screen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Grouped
public import OAI.NumberTheory.Langlands.Base.Regular

/-!
# Changing width in BX

Having installed shots for wide boxes, change to shots for narrow boxes
in the same sky, keeping the same peripherals.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

class BX : Prop where
  narrow
    {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
    {o : OrdFrame} {N : Sky o.kit B.R} [N.Good] [N.Grouped]
    {T : PlaceTower} {C : GField → ℝ} {E : Set Nat.Primes}
    (hE : E.Finite) (h2 : ⟨2, Nat.prime_two⟩ ∈ E) (h3 : ⟨3, Nat.prime_three⟩ ∈ E)
    (M : Sky.Screen B N (wide o T C E))
    (hm : M.Valid E o.labScale.rate 1) :
    ∃ M' : Sky.Screen B N (narrow o T C),
      M'.Valid E o.labScale.rate 1 ∧
      ∀ {p} (i : Meters.Ordinary.Name o p), M'.sample i = M.sample i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
