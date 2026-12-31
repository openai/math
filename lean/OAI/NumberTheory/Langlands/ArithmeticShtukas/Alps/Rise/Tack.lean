module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Relay

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Bridges
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Paint

/-!
# Cabin recore tacks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}

variable {k : Cabin} {ρ : k.Reindex x.cabin}
namespace Rise
open Timbral Cart Yard

/-- Credentials for mailing forms through a cabin recore. -/
structure Tack (x : Rise l y I) (s : g.Shop) (v : t.Valid) {k : Cabin}
    (ρ : k.Reindex x.cabin) (r : x.Forms t) : Prop where
  rd : x.RawD s r
  rd' : (x.recore k).RawD s (x.paint v ρ r)
  charter : m.toPodium.Charter s
  sound (i) : (r i).Sound

theorem Status.tack [JacketKit] {d d' : Deck U}
    (h : x.Status t f d r)
    (h' : (x.recore k).Status t f d' (x.paint v ρ r)) (c : m.toPodium.Charter s) :
    x.Tack s v ρ r :=
  ⟨h.rawD s c,h'.rawD s c,c,h.sound⟩

namespace Tack
variable (b : x.Tack s v ρ r)
include b
variable [JacketKit]

abbrev courier (i) :=
  t.courier v s (x.host i) ρ (r i) (b.rd.jD i) (b.rd'.jD i) b.charter (b.sound i)

def bridge (U : UFrame I) : Bridge (x.engine s r) ((x.recore k).engine s (x.paint v ρ r)) where
  Ω := I
  f := U.f
  l := id
  col _ := Unit
  r i _ := i
  maskL _ := ()
  maskR _ _ := ()
  enamel i := (b.courier i).enamel

end Tack
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
