module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualTape
public import OAI.NumberTheory.Langlands.Base.Relay
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.PrepAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Polar

namespace OAI.NumberTheory.Langlands.Base

open FundamentalCurve
open ArithmeticIntersections Arith Mixed
variable {B : Base} {F : GField} [IsCompactLie F.G]
  {d : DualSpindle B}

variable [B.R.Grouping] [B.R.GroupingEval]
private theorem spindleRelay [HaveCanSpec] [HaveTiltTrick] (hd : d.Good) (hl : d.Laws)
    (g : (d.label F).Mechanic) (p) (e : (B.prime p).Eval) :
    RelayWidth (d.label F) p e := by
  let := hd.primal
  let := hd.emitter
  intro w hw
  let v := B.sector p e F
  have hp : v.p = p := p_sector ..
  have n := (hd.spindle.holds hw).active (F := F) (Set.mem_univ _)
  have a := n.apex v
  rw [hp] at a
  refine ⟨1, _, a, ?_⟩
  intro A C ok X Y ax cy x s hs
  have k := ok.single
  let := HaveCanSpec.good (d.E.place F (.finite v))
  exact polar_cross (B.subsector_prime hp) (picks_sector ..)
    (hd.dual.place F (.finite v)) (d.E.place F (.finite v)).canSpec hs
    (d.s.slot w F X) (d.s.slot w F Y)
    (ax.trans (hl.kernel F hw _)) (cy.trans (hl.kernel F hw _))
    (g.ri k) (g.ri ok.sw.single)
    (g.epic k) (g.ker k)
    ((n.slot_rank X).trans (congrArg _ (min_eq_right x)))

public theorem leg_spindle [HaveCanSpec] [HaveTiltTrick] [B.Valid] [HaveSpindle] [HaveDual]
    [DualSpindleAPI] [Tape.Label.ArtinAPI]
    [HaveTapeTransfer] [ModesTheory.{0}] [WaveTheory.{0}]
    [Jet.SetupAPI] [SlotsAPI] :
    HasLegMatch B F := by
  obtain ⟨d,hd⟩ := exists_dualSpindle B
  have a := hd.laws.artin F
  have sp : (d.label F).Speaks (B.artin F) :=
    ⟨a.full,_,a.phase,Filter.Eventually.of_forall fun _ => rfl⟩
  refine ⟨_, _, _, sp, fun p e =>
    RelayWidth.legMatch sp.mechanic (spindleRelay hd hd.laws sp.mechanic p e) ?_⟩
  norm_num

end OAI.NumberTheory.Langlands.Base
