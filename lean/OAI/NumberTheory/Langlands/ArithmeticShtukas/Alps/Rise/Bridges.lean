module

public import OAI.NumberTheory.Langlands.Vase
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Twins
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Mirror

/-!
# Rise bridges: replay, change of deck
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}


open Cart

namespace Rise

variable (x s) {J : Type} {V : UFrame J}

def replayBridge (r : x.Forms t) (π : V.Reindex U) :
    Bridge (x.engine s r) ((x.pre π).engine s fun j => r (π j)) where
  Ω := J
  f := V.f
  l := π
  col _ := Unit
  r j _ := j
  maskL _ := ()
  maskR _ _ := ()
  enamel _ := mirror _

abbrev selfBridge (r : x.Forms t) (U : UFrame I) : Bridge (x.engine s r) (x.engine s r) :=
  x.replayBridge s r (.id U)

def inclBridge (r r' : x.Forms t) (U : UFrame I) : Bridge (x.engine s r) (x.engine s r') where
  Ω := I
  f := U.f
  l := id
  col _ := Unit
  r i _ := i
  maskL _ := ()
  maskR _ _ := ()
  enamel i := Cart.twins _ _ (r.tray i).kit.tokens

end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
