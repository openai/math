module

public import OAI.NumberTheory.BSD.Central.Deck.Core
public import OAI.NumberTheory.BSD.C08.Core.Defs
public import OAI.NumberTheory.BSD.C08.Kernel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {G : PhaseGroup} (R : Rot V G)

abbrev Rot.IsLawful : Prop := Deck.Laws A G R.Code R.tr

/-- Deck obtained from a rotation with the required laws.
We also supply scalar action and one arbitrary place of weight one. -/
@[implicit_reducible]
def Rot.deck [A.Ambient] [A.Scalable]
    (k : A.KLin Kalg) (v : A.Place) (hv : v.n = 1)
    (h : R.IsLawful) : Deck G where
  A := A
  k := k
  v := v
  v_n := hv
  Code := R.Code
  tr := R.tr
  laws := h

class Deck.Rotation : Prop where
  isLawful {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} (R : Rot V G) [R.Rich] : R.IsLawful

theorem Rot.isLawful [Deck.Rotation] [A.Ambient] [R.Rich] : R.IsLawful :=
  Deck.Rotation.isLawful _

end OAI.NumberTheory.BSD
