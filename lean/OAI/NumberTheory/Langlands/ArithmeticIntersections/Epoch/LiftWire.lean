module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.AmpStack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Criteria
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Valid.MotionValid

/-!
# Amplification in an extension with retractions

Useful to reflect an alignment assertion on countably many profiles.
Besides the general amplifier in EC bases we supply this variant,
requiring just retraction from diagonals. Input should also be
trimmed, dense, ambient, and have sufficiently many different ranks.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Arith

def Stack.Uplink {R : Arith} {I : Type} (a b : Stack R I) : Prop :=
  ∃ (S : Arith) (m : Map R S),
    S.Full ∧ S.Trimmed ∧ S.Ambient ∧ m.Strong ∧ m.HasRet ∧ (a.map m).Link (b.map m)

class LiftWireAPI : Prop where
  uplink {R : Arith} [R.IsDense] [R.Trimmed] [R.Ambient] [R.DiagRet]
    {P : PrimePlaces R}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {m : PrimeMotion P G}
    (reservoir : ∀ x : ℝ, 0 < x → ∃ A : R.Bundle, A.Neutral ∧ A.rank = x)
    (hm : m.Valid) (hh : m.Horizon) {Q Q' : EpochWire R G} {w : ℝ}
    (h : Q.Good m w) (h' : Q'.Good m w) :
    Stack.Uplink ⟨Q.bundle,Q.slot⟩ ⟨Q'.bundle,Q'.slot⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
