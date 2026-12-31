module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochTheory.EpochAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rich

/-!
# Epoch theorem with full window layering

For transfer:height (additional fidelity to the notion of stabilized
system).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Packet

/-- The arithmetic epoch theorem (`EpochTheory`) with the extra conclusion
that the system can be taken rich. -/
class EpochTheoryPlus : Prop where
  stage {R : Arith} [R.Ambient] {P : PrimePlaces R}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {m : PrimeMotion P G}
    (hm : m.Valid) (hh : m.Horizon)
    (Q : ℕ → EpochWire R G) (hq : ∀ n, (Q n).Good m (levelWidth n)) :
    ∃ (S : Space) (T : Stage G ℝ S), T.Indisc ∧ T.Rich ∧
      ∀ (p : Pack) (f : Profile G),
        (Q p.level).bundle.height ((Q p.level).slot f)
          = ENNReal.ofReal (Q p.level).bundle.rank * T.gauge 0 (T.slot p (.single 0 f))

end OAI.NumberTheory.Langlands.ArithmeticIntersections
