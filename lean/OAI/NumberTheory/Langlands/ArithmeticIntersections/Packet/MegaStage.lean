module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Quality
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Stage
public import OAI.NumberTheory.Langlands.PacketSat

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Criteria
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Valid.MotionValid

/-!
# Mega realization theorem API

Input epoch wires + any rank-one neutral bank into which these can
be plugged. Output a represented indiscernible saturated stage with
exact gauge; arithmetic extension retains ordinary places available.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {R : Arith} {W : Wires R}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Mega

/-- Matches a family of wire slots on active profiles. -/
def Active (M : Mega W) (T : Stage G ℝ M.space)
    (slot : (n : ℕ) → Profile G → (W.bundle (.inl n)).Cut) : Prop :=
  ∀ (p : Pack) (f : Profile G),
    M.putCut p.wire.place (slot p.level f) = T.slot p (.single 0 f)

/-- Represented stage properties not depending on the slots supplied. -/
structure Full (M : Mega W) (T : Stage G ℝ M.space) : Prop extends M.Quality where
  realizes : M.Realizes (T.gauge 0)
  indisc : T.Indisc
  sat_range : GaugeSat M.space (Set.range T.gauge)

theorem Full.sat {M : Mega W} {T : Stage G ℝ M.space} (h : M.Full T) :
    GaugeSat M.space {T.gauge 0} :=
  h.sat_range.mono (Set.singleton_subset_iff.mpr (Set.mem_range_self _))

end Mega

class MegaTheory : Prop where
  factory {R : Arith} [R.Ambient] {P : PrimePlaces R}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {m : PrimeMotion P G}
    (hm : m.Valid) (hh : m.Horizon)
    (Q : ℕ → EpochWire R G) (hq : ∀ n, (Q n).Good m (levelWidth n))
    (W : Wires R) (hw : ∀ k, (W.bundle k).rank = 1)
    (plug : (n : ℕ) → BPort (Q n).bundle (W.bundle (.inl n))) :
    ∃ (M : Mega W) (T : Stage G ℝ M.space),
      M.Full T ∧ M.Active T (fun n f => (plug n).cut ((Q n).slot f))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
