module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Scales
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSample
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Jet
public import OAI.NumberTheory.Langlands.LevelStage

/-!
# Displacement API (Paper II fc:disp)

For all slot jets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Level Topology
open scoped Ac

variable {B : Base}


namespace Tower.Level

variable [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

/-- Sweep for a slot-grade jet. Use raw profiles; in particular one may
use lower semicontinuous profiles for regular steps in the paper. -/
@[implicit_reducible] def slotSweep {r : ℝ} {t : Tape B.P r} (l : t.Label L.K)
    (w : ℝ) (a b : Profile L.K) : L.Sweep where
  jet := (L.stage false).jet (L.stage false) l L.sample w a b
  foot := tsupport (b - a)
  thick := ⇑(b - a)
  factor := t.mult * (b.moment - a.moment)

/-- All in scope at this level. Uniform displacement even as label, tape,
width and prior profile vary. -/
def slotSweeps : Set L.Sweep :=
  { s | ∃ (r : ℝ) (t : Tape B.P r) (l : t.Label L.K) (w : ℝ) (a b : Profile L.K),
    L.IsTape l ∧ l.slots.GOK w a b ∧ s = L.slotSweep l w a b }

variable {L}

theorem IsTape.slotSweep_mem {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} {w a b}
    (hl : L.IsTape l) (ok : l.slots.GOK w a b) :
    L.slotSweep l w a b ∈ L.slotSweeps :=
  ⟨_,_,_,_,_,_,hl, ok, rfl⟩

end Tower.Level

/-- Displacement at every Lie quotient of every valid tower. -/
class HaveDisplacement : Prop where
  lie {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (q : LieQuotient T.K) :
    (lie q).Displacement (lie q).slotSweeps

theorem Tower.displacement [HaveDisplacement] [B.R.NeutralTensor] [B.Valid] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] (q : LieQuotient T.K) :
    (lie q).Displacement (lie q).slotSweeps :=
  HaveDisplacement.lie q

end OAI.NumberTheory.Langlands.FundamentalCurve

