module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameSource.ComponentFrameSource
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.PalaceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameRealize
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Fanfare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelRestore
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SimultaneousTheorem
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ping
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pulse.Pop
import OAI.NumberTheory.Langlands.Gala
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Prance
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.ArtinLaw
import OAI.NumberTheory.Langlands.Base.Good

/-! Frames from toric tapes, via phase realization and compact clearance. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Filter

theorem frameSource [HaveTiltTrick] [HaveGroupingKit] [HaveCanSpec] [ETape.ReversalAPI]
    [LevelCoverAPI] [FrameRealize] [Jet.MotionAPI] [Jet.SetupAPI] [CoreAPI] [PalaceAPI]
    [Arith.TangentAPI] [EvalSimplex] [Base.VoteAPI] [HaveTapeTransfer]
    (toric : Toric.Theorem) : FrameSource := by
  constructor
  intro E B _ _ _ _ d T _ q _
  obtain ⟨_,_, -, u⟩ := toric E
  let v : Duo E B 0.54 := ⟨⟨_,u,E.valid_P⟩,_,d,B.valid_P⟩
  have hm := Tower.Valid.level q
  obtain ⟨y,l,_, yr, -, f,k,g⟩ := FrameRealize.choose v (LevelCoverAPI.cover _ _ hm)
  have h := phase_of_le hm f y.turns.full (fun _ _ => trivial) k
  have compact p a := PalaceAPI.at_prime q h y.turns.full y.mult a (tapeBandwidth_lt_logPrime p)
  have cf : ∀ᶠ p in cofinite, (∃ e, (T.motion q).h p e = 1) → p ∈ pool q := by
    filter_upwards [Tower.Valid.retained_cofinite q] with p a u using ⟨a,u⟩
  refine ⟨Pulse.mono (ping hm) cf,cf.mono (fun _ k e z => k ⟨e,z⟩),?_⟩
  intro r m
  obtain ⟨-,o,s⟩ := compact r m.1 m.2
  refine ⟨o,?_⟩
  intro sea f
  have a := s sea f
  refine ⟨exists_placement a.continuous a.uniform d,?_⟩
  intro places p δ lδ hδ
  obtain ⟨good,sync⟩ := p.sync δ lδ hδ
  obtain ⟨fare,t⟩ := h.idTariff y.turns.full
  let n : Noble y q.G := ⟨l,_,h,g,r,sea,a,_,good,by rw [yr]; exact sync, pool q \ {r},
    fun {p} a => ⟨a.2,a.1.1,(compact p a.1.1 a.1.2).1⟩,fare,t⟩
  exact ⟨_,_,_,n.valid,rfl,rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
