module

public import OAI.NumberTheory.Langlands.ArithPort
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Criteria
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Valid.MotionValid

/-!
# Equal-width amplification API

A strengthened replacement for the second marking comparison of
P8 §71.2, and the forward/backward system
comparison in P9 (`eg:pullback`).

In a valid Base, any two wires satisfying the epoch input criterion
at the same width, for the same motion, admit neutral passive amplifications
to an isomorphism matching **all** slots.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

class EpochAmplification : Prop where
  /-- Equal-width comparison. -/
  match_slots {B : Base} [B.Valid] {P : PrimePlaces B.R}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {m : PrimeMotion P G}
    (hm : m.Valid) (hh : m.Horizon) {Q Q' : EpochWire B.R G} {w : ℝ}
    (h : Q.Good m w) (h' : Q'.Good m w) :
    ∃ (A : B.R.Bundle) (p : BPort Q.bundle A) (p' : BPort Q'.bundle A),
      A.Neutral ∧ A.rank = 1 ∧ ∀ f, p.cut (Q.slot f) = p'.cut (Q'.slot f)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
