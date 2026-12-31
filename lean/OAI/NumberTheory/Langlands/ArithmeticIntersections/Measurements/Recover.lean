module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RecoveryAPI.KraftAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Dew
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.EscapeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.PoolHome
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.PoolLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LiteralHome
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LiteralLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.GroundPush
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.ChannelProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

/-! Recovery from finite sampling. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Filter Arith Elim

public theorem recover [LimitsAPI] [DiagonalFamilyAPI] [EscapeAPI]
    (sample : ∀ {I : Type} (c : Clock I)
      {R : I → Arith} [∀ i, Full (R i)],
      (∀ i, ∃ _ : LengthComplete (R i).N, Separating (R i).N) →
      ∀ J : (i : I) → Ribbon (R i).B, (∀ i, (J i).Valid) → ∀ S, Mist.Dampens c J S) :
    RecoveryAPI where
  recover := by
    intro I R _ sep c J hJ T L _ _ s v hv l F h r n _
    have existsBath := Mist.compact h (Literal.stable h) (fun S =>
      ⟨Hub.home T, Literal.home h r, Mist.pool_home hJ h r (sample c sep J hJ S)⟩)
    have resources : Resources T := by
      refine ⟨⟨v,hv⟩,fun a ha => ?_⟩
      let A i : (R i).Bundle := (J i).obj (-Real.log a)
      have neutral : ∀ᶠ i in c.U.f, (A i).Neutral := .of_forall fun i => (hJ i).neutral _
      have rank (i) : (A i).rank = a :=
        ((hJ i).rank _).trans (by rw [neg_neg, Real.exp_log ha])
      let b := l.bridge (UI.of_neutral ⟨a,.of_forall fun i => (rank i).le⟩ neutral)
      exact ⟨_, b.neutral neutral,
        tendsto_nhds_unique b.tendsto_rank (tendsto_const_nhds.congr fun i => (rank i).symm)⟩
    have channels : Channels (Literal h) :=
      Escapes.channels (EscapeAPI.escapes resources (Literal.stable h))
    obtain ⟨d,hd,⟨bath⟩⟩ := existsBath
    obtain ⟨k,rec'⟩ := Literal.recovery h channels hd bath n
    exact ⟨k.R,k.full,k.trim,k.m,k.strong,k.R.reg_of_coherent,r.push_exists k.strong _,rec'⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
