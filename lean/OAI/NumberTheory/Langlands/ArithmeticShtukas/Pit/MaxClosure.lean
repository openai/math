module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.MaxLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.MaxPlay
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.RingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Speaker.AmpClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.Fr.Valuation

/-! Mixed year play. Closure. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit

open LatticeModifications FundamentalCurve EN FieldSetup Supply _root_.Filter

variable {F : Type} [Field F] [NumberField F]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {K : LabelKit} {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}
  [GenericKit.{0}] [VelocityKit.{0}]
variable {P : Pit S L R} {E : Set P.Mic} {gear : Gears} {t : Tuner} {G : Subgroup T.K}
  {W : WireSys B.R.N} [W.Complete] [W.Independent]

attribute [local instance]
  haveTrajectory haveLocale ShellProof.shellAPI
  Compression.Closure.thermalAPI Compression.Closure.thermalNaturalAPI
  Fr.degreeAPI

private theorem enough_amp (tuned : P.Tuned gear E t) :
    Ample gear E := by
  intro d hd _ y
  have h := tuned.valid d hd
  exact @And.left _ _ (Speaker.fidelity (d.outpost gear) d.scope y h.vocal h.choir)

public theorem reinforcement (multi : P.Multitalented E G) (tuned : P.Tuned gear E t)
    (i : W.Emb L.unary) (cover : CoversUnary G i) :
    P.Reinforcement gear E t i := by
  exact reinforce multi tuned (enough_amp tuned) i cover

public theorem reception (multi : P.Multitalented E G) (tuned : P.Tuned gear E t)
    (i : W.Emb (L.prod (Option Unit))) (cover : CoversAxes G i)
    (low : CoversLow G i (L.axis none)) :
    P.Reception gear E t i := by
  exact receive multi (@FieldSetup.rings _ _ _ S) tuned (enough_amp tuned) i cover low

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit
