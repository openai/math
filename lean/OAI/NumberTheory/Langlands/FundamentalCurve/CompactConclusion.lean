module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactStage
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactDrop
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactPrime
import OAI.NumberTheory.Langlands.TapePrimes

/-! The compact arc theorem. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

variable [HaveCompactRead] [HaveMixed] [WindowCore] [HaveCanSpec]
    [FocusSlopeAPI] [DeviationAPI] [ChamberGrade] [EvalRank] [RedSpTensor]
    [TowerCompletionAPI] [LevelCoverAPI]

namespace Tower.Level.IsTape

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)

private theorem display [B.Valid] [T.Valid] [B.R.TraceKit]
    (v) : hl.Displayable v := by
  intro w d hd
  obtain ⟨q,hq,hv⟩ := (infinite_of_isSparse_compl hl.tape.sparse).exists_notMem_finset
    v.toFinset
  have hne : some q ≠ v := fun h => hv (by rw [← h]; simp)
  have h := hl.lit q hd
  obtain ⟨a,ha⟩ := hl.exists_candidate hd
  have g : h.Complete := fun X => ⟨_, ha.drop h hq hne hd ⊥⟩
  exact ⟨{
    beam := g.beam
    lands hc _ c _ x := (c.drop h hq hne (hd.earlier hc) x).lands g
    prime hp hv _ hu hd := image_realizes hp hu hq g hv hd
  }⟩

end Tower.Level.IsTape

public theorem HaveCompactArc.make [OptimizationAPI] (trace : ∀ R : Arith, R.TraceKit) :
    HaveCompactArc where
  arcLaws := by
    intro B _ _ T _ _ L _ _ _ hl v
    have := trace B.R
    exact Tower.Level.IsTape.resolve (hl.display v)

end OAI.NumberTheory.Langlands.FundamentalCurve
