module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arioso.Aria
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Sustain

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Ear
open Cyc FundamentalCurve LatticeModifications Compression

variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {K : LabelKit} {R : RateAtlas K}
variable {S : FieldSetup F} {L : T.Lock}
variable {A : Audition S L R}

structure Articulate (d : A.Ear) (m : Micro) : Prop where
  same {M} (w) {z : Msg S.Main Unit M} {x y : Traj d.p S.Main} :
    z.Valid → x.Sane → y.Sane → x.Fully y 1 → d.signal m w z x = d.signal m w z y
  jump {M w k} {z : Msg S.Main Unit M}
      {t : Pt d.p → Traj d.p S.Main}
      {x : (L.prod Bool).Flag (A.wire (R w M))} :
    RipeAt m k z → Vocalise t → Arioso t → (∀ i, (t i).Bounded k) →
    A.airy _ w x → d.r.Jump (d.signal m w z ∘ t) x
      (fun e => e + tolerance m ^ 2 * √w)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Ear
