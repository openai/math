module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Criteria
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Valid.MotionValid

/-!
# The epoch construction: basic theorem API

From arithmetic epoch wires (in emitter orientation) meeting `EpochWire.Good`
at all packet widths, produce a single stage retaining the arithmetic cost
of each slot in epoch zero.

This is the basic output needed by the phase and active-tape constructions
to identify costs with the stage prices.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Packet

/-- The arithmetic epoch theorem. -/
class EpochTheory : Prop where
  stage {R : Arith} [R.Ambient] {P : PrimePlaces R}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {m : PrimeMotion P G}
    (hm : m.Valid) (hh : m.Horizon)
    (Q : ℕ → EpochWire R G) (hq : ∀ n, (Q n).Good m (levelWidth n)) :
    ∃ (S : Space) (T : Stage G ℝ S), T.Indisc ∧
      ∀ (p : Pack) (f : Profile G),
        (Q p.level).bundle.height ((Q p.level).slot f)
          = ENNReal.ofReal (Q p.level).bundle.rank * T.gauge 0 (T.slot p (.single 0 f))

end OAI.NumberTheory.Langlands.ArithmeticIntersections
