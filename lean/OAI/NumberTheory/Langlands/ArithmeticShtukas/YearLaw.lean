module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Brief
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Certified
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainFlash
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.NaturalAPI

/-! Statement seam. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FundamentalCurve EN FieldSetup Supply

variable [GenericKit.{0}] [VelocityKit.{0}]

section
variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {K : LabelKit} {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}

structure Pit.Tuned (P : Pit S L R) (gear : Gears) (E : Set P.Mic) (t : Tuner) : Prop where
  sponsor : ∃ serve : Outpost (P.backdrop gear) → Prop,
    (∀ d ∈ E, ∀ [Subsingleton (Eval d.C)], serve (d.outpost gear)) ∧
    ∀ N, ∃ D, ArchFlash.Sponsor S t serve N D
  const : ∃ H : Geo finiteKit,
    ∀ d ∈ E, Compression.SameConstants H (d.geo.pull (R 1)) 1 1
  valid : ∀ d ∈ E, d.singer.Valid

end

class YearLaws : Prop where
  play {F : Type} [Field F] [NumberField F] {S : FieldSetup F} [IsEmpty S.clock.Aux]
    {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] {L : T.Lock}
    {K : LabelKit} {R : RateAtlas K} {P : Pit S L R} {gear : Gears} {E : Set P.Mic} {t : Tuner} :
    P.Certified E → P.Tuned gear E t → P.YearShow gear E t ∧ P.BriefShow gear E t

end OAI.NumberTheory.Langlands.ArithmeticShtukas
