module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Drum
public import OAI.NumberTheory.Langlands.Vase

/-! Era motion restriction. Syntactic only. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT Jetstream
open scoped Ac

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

namespace Rise.Season.Vase

variable (a : j.Vase s r U f D ι) (rd : x.RawD s r) (v : t.Valid)
    (e : Bool) (σ : x.Orbit)

/-- EP spin assay. -/
@[instance_reducible]
def gimbal :=
  Drum.gimbal a.office (rd.paper v j.L)
    (((x.pose v (x.ep e σ)).reel j U rd).film)

@[instance_reducible]
def dose : Dose (x.engine s r) D :=
  (a.gimbal rd v e σ).dose j.factor

variable [AddCommGroup D]

/-- D ballot. Every spin must earn. -/
@[instance_reducible]
def beta : x.Ballot s r D where
  allows fee q :=
    ∀ e σ, (a.dose rd v e σ).Earns a.old.st a.head fee q

end Rise.Season.Vase
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
