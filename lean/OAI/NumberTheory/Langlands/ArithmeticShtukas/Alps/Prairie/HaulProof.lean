module

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Maze.Spindrift

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Sleigh

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Prairie
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Haul

/-!
# Haul via Prairie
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
variable [JacketKit] [Dust.ChartKit]

theorem Prairie.hauls (P : Prairie μ c) : Haul μ c where
  bare _ b h h' _ _ m := b.lugpost (P.flat h) (P.flat h') (P.thin h).buoyant (P.thin h').buoyant
    ((b.sleigh (h.thin c).j.pennant).lugger _ m)
  paid := by
    intro _ _ _ _ _ _ _ _ M pay _ U k r _ ρ b d h h' _ _ m
    have a := P.plates pay h
    have e := P.docket pay h' (M.floatChest _ k d ρ)
      ((pay.earns h'.toStatus h'.high).recore _ _)
    have g := M.spindrift k d ρ b (pay.earns h.toStatus h.high)
    exact b.lugpost (dues_sound b.rd a) (dues_sound b.rd' e)
      (P.paid pay h).buoyant (P.paid pay h').buoyant
      (g.spinnaker.lugger U m)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
