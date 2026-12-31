module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.PassportLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Radiance
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.GlowClose
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.JewelerClosure

/-!
# Passport closure
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications

public theorem passportLaw : PassportLaw := by
  let := liberty
  constructor
  intro K _ _ S p l y P I A _ T x U m lamp _ r j v c g pay valid s claim
    b b' spare z z' u u' left right bank
  rcases claim with ⟨⟨_,_,_,satin⟩,e,pawn,spark⟩
  let staff := v.staff b' z'
  have shared : Bond (j.duo r.cab staff) (j.bourse r.cab staff)
      v.bar v.i v.d.satellite.width j.Ω e :=
    (Gold.jeweler (pay.wages j valid staff bank.valid)).bond satin pawn _ _
  obtain ⟨_,_,enrolled⟩ := bank.enrolled
  have rad := (pay.wages j valid staff bank.valid).radiance
  have openBook := earnedLots v.i (bookOpen rad v.i) enrolled bank.wide bank.yaw
  have margin : 0 < v.margin :=
    mul_pos (add_pos valid.weak.pos one_pos) (v.i.2.1.trans_le v.i.2.2)
  exact Liberty.detect v.d b b' _ (j.bourse r.cab staff) _ _ v.i v.margin _ _ u u' s e
    left.ready right.ready spare ⟨P.i,P.i.2⟩ margin bank.yaw
    left.paid left.motor right.paid right.motor openBook shared spark

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
