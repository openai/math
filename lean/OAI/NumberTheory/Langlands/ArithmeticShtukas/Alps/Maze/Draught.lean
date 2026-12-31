module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabinet
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Weight

/-!
# Cabinet pricing via year weights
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
open Wall Mitten Lander Teller Custodian

variable {Flt : Fleet B.rates p} {d : Deck U}
variable {μ : Mist l y t}
variable {c : t.DayRights s l y Flt} {w : m.Warranty s l Flt}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

open Rise Rise.Season

namespace Maze
open Podium

variable (M : Maze t w z L Q)
variable (k : Floor z U)

namespace Floor

abbrev board (t : Timbral m) := t.here (Mitten.bankHost z k.cabin)
abbrev back (t : Timbral m) := t.hereBack (Mitten.bankHost z k.cabin)
abbrev issuer (t : Timbral m) := t.issuer (Mitten.bankHost z k.cabin)

end Floor

abbrev Chest (t : Timbral m) (s : g.Shop) (L : Legend l y Z σ) :=
  Cabinet (k.run t s) L.O

variable (C : Chest k t s L)
variable (d : Q.Yaw) (b : Bool) (i : I)

abbrev tag : (k.board t).FieldTag (k.back t) g (k.paid.level i) :=
  fun a => (C i (M.remit d b) a).clip

abbrev dye := Podium.dye (k.back t) (Cloud.normalize (width z)) (M.tag k C d b i)

lemma docket_stamp (r : k.x.Forms t) (A) :
    (M.docket k r C d b).cut i A =
      (k.issuer t).stamp s (r i) (M.dye k C d b i) A := rfl

abbrev chilled := cool (k.back t) (M.tag k C d b i)

variable {k} {r : k.x.Forms t}

lemma chilled_sales (h : M.Earns k r v) : M.chilled k (M.sales k) d b i :=
  fun a => h.earned.sal i _ a

end Maze
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
