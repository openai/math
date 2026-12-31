module

meta import OAI.NumberTheory.Langlands.ArithmeticShtukas.PalisadeTools.FinishTyped

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Streamer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Maze.Draught
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bauble

/-!
# A streamer on hauled sales
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open scoped PalisadeTools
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
variable [JacketKit]


namespace Maze

abbrev Floor.abroad (k : Floor z U) (d : Deck U) (k' : Cabin) : Floor z U :=
  ⟨d,k',k.H⟩

variable (M : Maze t w z L Q)
variable (k : Floor z U) (d : Deck U)
variable {k' : Cabin} (ρ : k'.Reindex k.cabin)

variable (v) in
abbrev floatChest : Chest (k.abroad d k') t s L :=
  M.chief.recore s (k.abroad d k').c k.H (width z) v k.c (fun _ => ρ)

variable [Dust.ChartKit]
variable {r : k.x.Forms t}
variable (b : k.x.Tack s v ρ r) (h : M.Earns k r v)
include h

lemma spindrift :
    b.Streamer k.paid.pennant
      (M.plates k r)
      (M.docket (k.abroad d k') (k.x.paint v ρ r) (M.floatChest v k d ρ)) := by
  intro y e i A sub plain
  finish_typed t.bauble v s (bankHost z k.cabin) ρ (r i)
    (b.rd.jD i) (b.rd'.jD i) b.charter (b.sound i)
    (e := k.paid.level i)
    (Cloud.normalize (width z))
    (M.tag k (M.sales k) y e i) (M.chilled_sales y e i h) A sub plain

end Maze
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
