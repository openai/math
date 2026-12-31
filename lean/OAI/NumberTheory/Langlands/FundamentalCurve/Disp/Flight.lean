module

import OAI.NumberTheory.Langlands.LieInstance
import OAI.LieTheory.Langlands.SmoothBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Essential
public import OAI.NumberTheory.Langlands.FundamentalCurve.IsAJStep.Step
public import OAI.NumberTheory.Langlands.FundamentalCurve.BraidFee
import OAI.NumberTheory.Langlands.FundamentalCurve.Disp.Bench
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Broad
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Guards
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TraceInstance
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDepthPair.DepthPair
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.RectClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidPrepClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidContactClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.IntervalAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.BandAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotJetAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RealizeGrade
import OAI.NumberTheory.Langlands.Profile.GroupRoof
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLevelAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Packet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AJStepClosure
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Disp
section
open Tower Level ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (q : LieQuotient T.K)

/-- Slot jet scope for this label; applies also to the zero-prior slot jet.
-/
structure Ticket {r : ℝ} {t : Tape B.P r} (l : t.Label q.G) : Prop where
  setup : SlotSetup l (lie q).sample
  slots : SlotJetTheory .all l (lie q).sample
  horizontal : ((lie q).stage false).Horizontal (lie q).sample
  all : ((lie q).stage false).AllSlots l
  exactJet : ((lie q).stage false).ExactJetLaws ((lie q).stage false) l (lie q).sample
  iso {w a b} : l.slots.GOK w a b → (((lie q).stage false).realizeGrade l w a b).IsIso

  zero : l.Regular 0
  step {p} : IsAJStep p → l.Regular p
  ae {p p'} : p.toFun =ᵐ[TimeGroup.kappa q.G] p'.toFun → l.Regular p' → l.Regular p
  grade {a p w} : l.Regular a → l.Regular p → (a+p).mass < w → l.slots.GOK w a (a+p)

/-- Full displacement result and scope at one Lie level. -/
structure Flight : Prop where
  displacement : (lie q).Displacement (lie q).slotSweeps
  essential : (lie q).Displaces (lie q).essSweeps
  ticket {r : ℝ} {t : Tape B.P r} {l : t.Label q.G} :
    (lie q).IsTape l → Ticket q l


end

open Tower Level ArithmeticIntersections Arith

attribute [local instance]
  rectangleTheory braidPrepTheory contactTheory HaveCompact.proved HaveDepthPair.proved
  spot_proved SlopeKit.proved TotalOnKit.proved
  HaveContact.proved haveWave
  IntervalAPI.proved BandAPI.proved SlotJetAPI.proved JetLevelAPI.proved Jet.PacketAPI.proved

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]


variable (q : LieQuotient T.K)

omit [B.Valid] [T.Valid] in
private theorem fill : RoofFill q := by
  intro S h
  obtain ⟨A,hA⟩ := Profile.fillsRoofs_groupTest h
  exact ⟨A, { hA with good := fun i => ⟨hA.good i, (hA.good i).smooth.continuous⟩ }⟩

private theorem dial : HasDial q := by
  intro v lo hi pos le
  obtain ⟨b,d,h⟩ := exists_depthPair (Tower.Valid.level q) v pos le
  have e (z x : TimeGroup q.G) : (z * x * z⁻¹).1 = x.1 := by
    simp [mul_assoc]
  refine ⟨b,d,fun z x => h.left_eq (e z x),fun z x => h.right_eq (e z x),h.covers,
    h.left,h.right,fun w x => ?_, fun w x => ?_⟩
  · unfold valOn
    split
    · rename_i hw; exact h.lower (by simpa using hw) x
    · simp
  · unfold valOn
    split
    · exact h.upper w x
    · rename_i nw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at nw
      simp [h.outside nw.1 nw.2]

attribute [local instance] HaveTiltTrick.proved

private theorem iso [B.R.NeutralTensor] : GradeIso q := by
  intro r t l w a b h ok
  exact ((slotJets h).lift (horiz h).cutExact).realizeGrade_iso ((all h).gok ok)

theorem fees : HaveBraidFee where
  braidFee := fun h ok => fee h ok

theorem displacement : HaveDisplacement where
  lie q := (bench (iso q) (fill q) (dial q)).displacement

theorem flight [B.R.NeutralTensor] : Flight q := by
  have := displacement
  refine ⟨T.displacement q, ess_displaces q, ?_⟩
  intro r t l h
  exact {
    setup := setup h
    slots := slotJets h
    horizontal := horiz h
    all := all h
    exactJet := exactJet h
    iso := iso q h
    zero := h.regular_zero
    step := h.regular_step
    ae := congrRegular
    grade ha hp broad := broad_grade h ha (h.regular_add ha hp) broad
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Disp
