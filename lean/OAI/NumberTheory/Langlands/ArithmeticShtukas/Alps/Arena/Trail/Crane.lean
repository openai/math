module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Clinker

/-! The protocol needed for each amendment step. -/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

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
variable {a : Arena x t s U f D ι}

open Sparks Flue
namespace Arena
variable {A : I → Tokens} {μ : I → Marker}

namespace Trail
variable {k : a.Trail}

abbrev Lantern (k : a.Trail) (Y : I → Tokens) :=
  Logs k.engine (fun v => Y v.1)

structure Shuttle (k : a.Trail) (μ : I → Marker) (A Y : I → Tokens)
    (fire : Logs a.engine Y) (heat : k.Lantern Y) : Prop where
  red : Red a.old.st fire
  ruddy : Red k.edict.st heat
  live : Live k.edict.st k.office.lamp heat
  sparks {H : a.Deeds A} {K : a.Deeds (fun i => A i ∪ Y i)} {T S} :
    k.Loan μ H T → k.Loan μ K S → OneSpark a.old.st μ fire H K →
    OneSpark k.edict.st (fun v => μ v.1) heat T S

def Crane (k : a.Trail) :=
  ∀ {z μ A y Y}, Beacon a.old.st z μ A → Ladder a.old.st μ A y Y →
    Sluggish U (fun n =>
      let R := fun i => Y (n i) i
      Rung a.old.st μ A R ∧ ∃ d e, k.Shuttle μ A R d e)

end Trail
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
