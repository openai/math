module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactProofLevels
public import OAI.NumberTheory.Langlands.FundamentalCurve.StabCompat
public import OAI.NumberTheory.Langlands.Prelim
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
import OAI.NumberTheory.Langlands.Marginal
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GalCompatible
import OAI.NumberTheory.Langlands.TimeGroup.ArchLemmas
import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas

/-!
# Completing contact assembly
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Tower.Level

theorem Tower.artinContact [HaveContactDepth] [ArtinLevelAPI] [HaveStabCompat]
    [PrelimTheory] [ArchTheory]
    {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    ArtinContact T.K := by
  have sur (x : PlacePt T.K) :
      ∃ v e, ((full : T.Level).compactPt v e).asPlacePt = x :=
    ⟨_,_,congrArg CompactPt.asPlacePt x.asCompactPt.compactPt_eval⟩
  have lvl := ArtinLevelAPI.level B
  constructor
  · intro x F v hv
    obtain ⟨i,e,rfl⟩ := sur x
    cases i with
    | none =>
      obtain ⟨w,hw,_⟩ := T.place_conj e F
      rw [hv] at hw
      cases hw
    | some p =>
      rw [T.place_eq_sector p e F] at hv
      cases hv
      refine (T.proj_artin F).contactOn_eq (lvl F) _ _ (FinPlace.primeLambda_one _) ?_
      intro b hb
      exact B.prelim.prime_depth F p e ((contactLaw (lvl F)).cone hb)
  · intro x F v hv
    obtain ⟨i,e,rfl⟩ := sur x
    cases i with
    | some p =>
      rw [T.place_eq_sector p e F] at hv
      cases hv
    | none =>
      obtain ⟨w,hw,hc⟩ := T.place_conj e F
      rw [hv] at hw
      cases hw
      refine ⟨_, hc, (T.proj_artin F).contactOn_eq (lvl F) _ _
        (TimeGroup.finiteOffOne_archLambda _).zero ?_⟩
      exact B.conjLaw.sees F e

attribute [local instance] Tower.artinContact

namespace Contact

open ArithmeticIntersections

variable [ArtinLevelAPI] [HaveStabCompat] [PrelimTheory] [ArchTheory]
  [HaveContactDepth] [HaveWave] [Legwork] [Arith.ChamberGrade]

theorem contacts : HaveContact where
  artinContact := Tower.artinContact
  marginalContact _ := ArtinContact.marginal _
  plusContact _ := ArtinContact.plus _
  waveContact := waveContact

theorem contactsMixed : HaveMixed := by
  have := contacts
  exact mixed

end Contact

end OAI.NumberTheory.Langlands.FundamentalCurve
