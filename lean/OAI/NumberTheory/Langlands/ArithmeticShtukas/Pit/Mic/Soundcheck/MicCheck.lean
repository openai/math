module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Hosts
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Chimes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Mic
open FundamentalCurve LatticeModifications

variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {K : LabelKit} {R : RateAtlas K}
variable {S : FieldSetup F} {L : T.Lock}
variable [GenericKit.{0}] [VelocityKit.{0}] [LMS.CompletionTheory.{0}]

variable {P : Pit S L R}

/-- Chamber and horizontal prerequisites for jump propagation at a donor. -/
structure Soundcheck (d : P.Mic) : Prop where
  valid : d.singer.Valid
  hosts : ∃ mix, d.vocal.Hosts d.choir mix ∧ d.r.Chimes mix.watch ∧
    ∀ {U g}, mix.watch U g → Jensen.On (FB.system d.C) U g

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Mic
