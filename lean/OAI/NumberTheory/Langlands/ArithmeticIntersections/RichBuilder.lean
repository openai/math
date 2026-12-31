module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochTheoryPlus.Rich
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.OutcomeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceUL
public import OAI.NumberTheory.Langlands.RankQuot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Richen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Arithmetic.Outcome
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Assemble
import OAI.NumberTheory.Langlands.RankUL.WindowULExists
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# Construction for EpochTheoryPlus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Packet Epoch
open scoped NNReal

section

variable {R : Arith} {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {m : PrimeMotion P G}
  {B : Wires R} {O : Outcome B}

private theorem fee_invariant (E : Seed B m) (g : Sym) (p : Pack) (c : Cell G)
    (h : E.fee O p c) : E.fee O (g • p) c := by
  intro ε hε
  filter_upwards [h ε hε] with a ha
  intro t
  obtain ⟨y, hy, yl, yg⟩ := ha t
  refine ⟨g • y, ?_, ?_, ?_⟩
  · exact (O.smul_image g p.wire _).symm.le.trans ((O.space.rename g).mono hy)
  · rw [O.space.len_smul]
    exact yl
  · rw [Space.Gauge.val_smul]
    exact yg

private theorem good_invariant (E : Seed B m) (g : Sym) (p : Pack) (a) (c : Cell G)
    (h : (E.source O).good p a c) : (E.source O).good (g • p) a c :=
  ⟨h.1, fee_invariant E g p c h.2⟩

private theorem assemble_rich [T2Space G] [SecondCountableTopology G]
    [RankQuotients.{0}] [Arith.EvalRank]
    {V : Space} (U : Space.UL orderFrame (fun _ => O.space) V)
    (hm : m.Valid) (hh : m.Horizon) (E : Seed B m) :
    ∃ T : Stage G ℝ V, T.Indisc ∧ T.Rich ∧ T.slot = (E.source O).slots U ∧
      T.gauge = (E.source O).gauges U := by
  obtain ⟨T, hT, hs, hg, good, ul⟩ :=
    assemble_full U hm hh E (fun W _ hw => U.exists_window W hw)
  have backed (i j) (_ : i < j) (c : Cell G) :
      Strata.Backed (fun d => T.horizon j i c d) :=
    Strata.Backed.ul (Q := U.toRankUL)
      (W := fun k d => band hm O j i c d k)
      (fun d => Classical.choice (ul j i c d))
      (fun k => (Strata.Arithmetic.backed_band _ O).rescale _ _)
  obtain ⟨W, rich, es, eg⟩ :=
    Strata.richen backed (by rw [good]; exact good_invariant E)
  exact ⟨W, by unfold Stage.Indisc; rw [es]; exact hT, rich, es.trans hs, eg.trans hg⟩

end

-- As in epochTheory_of, with richer assembly.
theorem epochTheoryPlus_of [RankQuotients.{0}] [Arith.EvalRank] [OutcomeAPI] [Space.ULExists] :
    EpochTheoryPlus := by
  constructor
  intro R _ P G _ _ _ _ _ _ _ _ m hm hh Q hq
  let n : Tag → ℕ := Sum.elim id (fun _ => 0)
  let B : Wires R :=
    ⟨fun t => (Q (n t)).bundle, fun _ => (hq _).neutral, fun _ => (hq _).rank_pos⟩
  let E : Seed B m := ⟨fun k => (Q k).slot, hq⟩
  obtain ⟨O⟩ := OutcomeAPI.build B
  obtain ⟨V, ⟨U⟩⟩ := Space.exists_ul orderFrame (fun _ => O.space) place_small
  obtain ⟨T, hT, rich, hs, hg⟩ := assemble_rich U hm hh E
  refine ⟨V, T, hT, rich, fun p f => ?_⟩
  rw [hs, hg, Source.slots_zero, Source.gauges_zero, Seed.source_slot]
  change _ = _ * O.gauge _
  erw [Outcome.gauge_image]
  exact (ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (hq p.level).rank_pos).ne'
    ENNReal.ofReal_ne_top).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
