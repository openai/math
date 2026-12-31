module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling.Good.Reads
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Vouch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Canon
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Crossing

/-! # Calibration assuming arithmetic anchoring -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South

open FundamentalCurve

theorem assemble [LevelSourceAPI] [HaveDiagFlat] [BandContactAPI]
    [SecantAPI] [RankQuotients.{0}]
    (anchor :
      ∀ [GenericKit.{0}]
        {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
        [T.Valid] [SecondCountableTopology T.K] [Evaluators T.K]
        {L : T.Lock} {A : T.Atlas} [A.Valid] [A.Unit] {s : Audio L},
        s.Good A → Anchored A s) :
    SouthKit where
  meridian := by
    intro _ _ _ _ B _ _ T _ _ _ _ _ _ _ _ _ _ L _ _ _ _ _ _ A _ _ x y i r hr _ _ _ hw
    have := L.canFold
    refine ⟨fun hs => hs.reads hr, itself hr.ne hw A,
      fun hs _ fw => vouch hs (anchor hs.song) hr.ne fw hw, ?_⟩
    intro song good l
    obtain ⟨I,U,s,hs,e⟩ := canon x y good l
    exact ⟨I,U,s,hs,fun _ fw => mask hs fw hr.ne e⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
