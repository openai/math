module
public import OAI.NumberTheory.BSD.C02.LA.Covers
public import OAI.NumberTheory.BSD.C02.Landing.Record
public import OAI.NumberTheory.BSD.C02.Entropy.Request

set_option autoImplicit false
public section

namespace OAI.NumberTheory.BSD.C02

class Playback [Timbre] : Prop where
  recording (B : Bench) (R : Run B) (hr : R.Honest) (a : ∀ v : B.F.Pl, Tower v)
      (P : Album B) (hc : P.Covers R) :
    Nonempty (Recording R P (diorama B.size a) (goals B.C B.size a))

end OAI.NumberTheory.BSD.C02
