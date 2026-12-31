module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Vault
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Vase.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Issuer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Colors
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Day
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sparkler

/-! Era minting: bare-axis and paid-axis syntax -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT
open scoped Ac
open Filter Cart Wall

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}
variable {r : x.Forms t} {hp : m.Polished} {n : x.Pages m}
  {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
  {Flt : Fleet B.rates p} {d : Deck U}

namespace Florin

/-- The canonical marker print at an endpoint. -/
abbrev note {T : Theme I} (r : T.Records) (f : Face) : I → Print :=
  fun i => ⟨r.tray i, (r.scale i).unit (r.mark f i)⟩

abbrev design (S : FieldSetup F) (f : Face) : Design :=
  ⟨f, dims S⟩

abbrev colors (S : FieldSetup F) (Q : Counter K f) :=
  Colors.pattern Q (f.light (dims S))

def colored {M : Machine I} (Q : Counter K f)
    (x : ∀ i, Smith (M.R i)) (sp : Sparkler M Q.Yaw) (i) :
    Ink Q.footing.Ray (M.R i) where
  aux := (x i).aux
  coin a k := sp.splice (Colors.fee Q a) k i

end Florin

open Florin

namespace Arena

variable (a : Arena x t s U f D ι)

abbrev note := Florin.note a.r f

abbrev acceptsD := a.vase.allow a.rd a.v

abbrev mintsD (i : I) : Smith (a.engine.R i) :=
  (t.costume s (x.host i)).issuer (a.r i)

namespace Trail

variable {a} (k : a.Trail)

abbrev acceptsEP : Allow k.engine D :=
  (k.office.lease k.edict.st).pass false

abbrev mintsEP (i : x.Rows) : Smith (k.engine.R i) :=
  (m.costume a.hp s).issuer (k.n i)

end Trail

section Bare

variable (a : Arena x t s U f Idle f)

/-- Bare-axis ink, D. -/
@[instance_reducible]
def silver (u : I → Print) : Vault (design S f).pattern a.engine where
  ink i := (design S f).ink (a.mintsD i)
  t := u
  allow := a.acceptsD

variable {a} in
/-- Bare-axis ink, EP. -/
@[instance_reducible]
def Trail.silver (k : a.Trail) (u : x.Rows → Print) :
    Vault (design S f).pattern k.engine where
  ink i := (design S f).ink (k.mintsEP i)
  t := u
  allow := k.acceptsEP

end Bare

section Paid

variable (Q : Counter K f) (a : Arena x t s U f Q.Yaw Q.ι)

/-- Paid-axis ink, D. -/
@[instance_reducible]
def gold (sp : Sparkler a.engine Q.Yaw) (u : I → Print) :
    Vault (colors S Q) a.engine where
  ink := colored Q a.mintsD sp
  t := u
  allow := a.acceptsD

variable {a} in
/-- Paid-axis ink, EP. -/
@[instance_reducible]
def Trail.gold (k : a.Trail) (sp : Sparkler k.engine Q.Yaw) (u : x.Rows → Print) :
    Vault (colors S Q) k.engine where
  ink := colored Q k.mintsEP sp
  t := u
  allow := k.acceptsEP

end Paid

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
