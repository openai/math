module

public import OAI.NumberTheory.Langlands.Vase
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Post

/-!
# Desk with allowance for policy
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



namespace Rise.Season.Vase

open Cart

variable (a : j.Vase s r U f D ι) (rd : x.RawD s r) (v : t.Valid)

def allow : Allow (x.engine s r) D :=
  fun p q m => (a.office.lease a.old.st).pass false p q m ∧
    (rd.guard v j.L).OK U m

def poseDesk (z : x.Pose v) (mark : I → Marker) : Desk (x.engine s r) D ι where
  st := a.old.st
  head := a.head
  read := a.read rd z
  mark := mark
  allow := a.allow rd v

abbrev desk (p : x.Reads) := a.poseDesk rd v (x.pose v p)

end Rise.Season.Vase
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
