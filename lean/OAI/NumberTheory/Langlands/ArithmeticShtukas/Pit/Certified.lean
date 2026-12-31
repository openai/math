module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.LowFlag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Air

/-! The main output of the direct pulse backend. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FundamentalCurve EN Filter
variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {K : LabelKit}

namespace Pit
variable {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}
variable [GenericKit.{0}] [VelocityKit.{0}] [T.ProductLaws]

/-- Pulse results with static thermal archive. -/
structure Certified (P : Pit S L R) (E : Set P.Mic) : Prop where
  laws : P.audition.Laws (Mic.ear '' E)
  air : P.audition.Air
  signal : ∀ d ∈ E, ∀ {M : Lab finiteKit} m w (z : Compression.Msg S.Main Unit M) t,
    P.airy d.sys w (d.ear.signal m w z t)
  anchor (M : Lab finiteKit) (w : PosReal) : ∃ x : L.unary.Flag (P.staff.wire (R w M)),
    ∀ d ∈ E, d.r.still.flag x = d.hears ((RayBeam.anchors R d.geo M).take w)
  hum (m : Micro) (ι : Type) [Fintype ι] (w : PosReal) :
    ∃ x : L.unary.Flag (P.staff.wire (R w (m.spareLab ι))),
      ∀ d ∈ E, d.r.still.flag x = d.hears ((m.hum ι).take w)

end Pit
end OAI.NumberTheory.Langlands.ArithmeticShtukas
