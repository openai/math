module

public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Priced
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-! Securing phases for Artin levels. -/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

/-- Essential output of assembly for Artin levels. -/
structure Artin {B : Base} {L : ℝ} {t : Tape B.P L}
    (F : GField) (l : t.Label F.G) : Prop where
  tape : t.Valid
  full : t.Full
  uses : t.uses = Set.univ
  label : l.Valid
  priced : Priced F l
  localAt {p} : p ∈ (B.artin F).retained → l.LocalAt p ((B.artin F).h p)

class ArtinAPI : Prop where
  separation {R : Arith} [Arith.Ambient R] [Arith.IsDense R]
    {P : PrimePlaces R} {L : ℝ} {t : Tape P L} (F : GField) {l : t.Label F.G} :
    t.Valid → l.Valid → Priced F l → l.Separation
  phase {B : Base} [B.Valid] {L : ℝ} {t : Tape B.P L}
    {F : GField} {l : t.Label F.G} :
    Artin F l → l.Phase (B.artin F)

lemma Artin.phase [ArtinAPI] {B : Base} [B.Valid] {L : ℝ} {t : Tape B.P L}
    {F : GField} {l : t.Label F.G} (h : Artin F l) :
    l.Phase (B.artin F) :=
  ArtinAPI.phase h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections

class HaveArtinLabel : Prop where
  exists_tape (B : Base) [B.Valid] (F : GField) :
    ∃ (t : Tape B.P (1/50)) (l : t.Label F.G), Tape.Label.Artin F l

end OAI.NumberTheory.Langlands.Base
