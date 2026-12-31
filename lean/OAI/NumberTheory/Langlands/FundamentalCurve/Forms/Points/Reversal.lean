module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points.PassageBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points.ReverseTune
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Tune.Sound

/-! Reversal on forms. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points
open CategoryTheory

variable {k : Type} [Field k]
variable (P Q : Points k)


open Sites Retune

variable {P Q} in
def passageOfVoice (v : @Voice k k _ _ P Q (Retag.refl k) true) :
    P.Passage Q where
  hymn d := @Voice.omega k k _ _ P Q _ _ v _ d
  send_hymn {R S d d' _} h x :=
    (@Voice.natural k k _ _ P Q _ _ v R S d d' _ h x).symm
  hymn_act {R d} := @Voice.act k k _ _ P Q _ _ R v d
  hymn_smul {R d} x z := @Voice.smul k k _ _ P Q _ _ R v d z x
  small_iff {R d} x := (@Voice.small k k _ _ P Q _ _ v R d x).symm

def reversePassage [h : @HaveOmega k _ P] [j : @HaveOmega k _ P.reverse] :
    P.Passage P.reverse :=
  passageOfVoice (@Tune.sound k k _ _ P P.reverse _ _ P.reverseTune h j)

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points
