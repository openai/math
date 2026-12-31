module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Solo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cantabile

/-!
# BP Display estimate, API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open EN LatticeModifications

namespace Timbral

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes}
variable {J : WireSys B.N}

def Song (d : Place.Actual B p) (f : Film p J d.cast) : Prop :=
  ∀ w, Cantabile f (d.choir.model w) (fun A => B.rep.wire (B.rates w A))
    (fun x => d.vocal.draw (repeated x))

end Timbral

/-- The BP solo estimate API. -/
class Aria [Wires.ExtensionKit.{0,0}] [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Blend]
    [VelocityKit.{0}] : Prop where
  solo {B : Backdrop} {p : Nat.Primes} {d : Place.Actual B p} (t : Timbral d)
      {J : WireSys B.N} (f : Film p J d.cast) {good : ∀ {X}, J.pred X → Prop} :
    d.vocal.Good → t.Valid → Timbral.Song d f →
    f.Wind d.R d.emb t.pod t.slots good → t.Solo

end OAI.NumberTheory.Langlands.ArithmeticShtukas
