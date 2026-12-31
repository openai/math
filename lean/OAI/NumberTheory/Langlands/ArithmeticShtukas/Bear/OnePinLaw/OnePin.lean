module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Pod

/-! One sightline suffices to pin a source. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Cache

variable {ι : Type} (U : Studio ι) {L : Lab ι} {c : Seal.Mode}
variable {M : Type}

variable {U} {v : U.seed.Obj} {P : Pod U M v} {b : ℕ}
variable {Y : Mint U.heart} {r : ℝ} {d : U.Sightline L c Y}
variable {X : ((U.stage L).sec c).C.Obj} {a : X ⟶ ((U.stage L).gen c).obj v}

def OnePinLaw : Prop :=
  ∀ {ι : Type} {U : Studio ι} {L : Lab ι} {c : Seal.Mode} {M : Type}
    {v : U.seed.Obj} {P : Pod U M v} {b : ℕ}
    {Y Y' : Mint U.heart} {r r'} {d : U.Sightline L c Y} {d' : U.Sightline L c Y'}
    {X : ((U.stage L).sec c).C.Obj} {a : X ⟶ ((U.stage L).gen c).obj v}
    {p : U.test.Packet} {h : U.roll.live v p},
    U.Valid L b → c.up → Mor.Monic (P.pin p) →
      Y.Good r → Y'.Good r' → P.Pins d a p h → P.Pins d' a p h

theorem OnePinLaw.based (law : OnePinLaw)
    [GeneralizedBooleanAlgebra M] {Ω}
    (u : U.Valid L b) (up : c.up) (g : P.Ready Ω) (y : Y.Good r)
    (h : ∀ p k, P.ok p → P.Pins d a p k) :
    P.Based a :=
  fun y' _ p k t => law u up (g.mono t) y y' (h p k t)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
