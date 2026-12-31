module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Recore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Backing

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exchange
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.CourierFlint

/-! Retain print; carry coins across Tack. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Florin

open LatticeModifications Place Supply PIT
open scoped Ac
open Filter Cart Wall

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p₀ : Nat.Primes}
variable {l : S.Scope p₀} {y : ℕ → S.QuakeShape}
variable {m : Actual B p₀} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {Flt : Fleet B.rates p₀}
variable [JacketKit] [Dust.ChartKit]
variable {μ : Mist l y t} {c : t.DayRights s l y Flt}

set_option backward.isDefEq.lazyProjDelta false in
theorem Backer.recore (back : Backer μ c) : Recore μ c where
  silver {f I U x r d d' k} ρ b h h' H H' run run' {u} agree p p' := by
    have a := back.silver h H run
    have a' := back.silver h' H' run'
    have pu := a.ages.paper agree
    have pu' := a'.ages.paper agree
    refine (h.silver_well a u p).wire (h'.silver_well a' u p') pu pu'.toPaper
      (.inl pu'.full) tendsto_id rfl (fun _ _ => rfl) ?_
    refine .of_forall fun i => ⟨fun _ => rfl, fun _ _ _ sub pl => ?_⟩
    exact t.courier_coin c.amber.valid s (x.host i) ρ (r i) (b.rd.jD i) (b.rd'.jD i)
      b.charter (b.sound i) sub pl
  gold {f Z σ z L R K Q M} pay {I U} k {r k'} ρ b d h h' {u} agree p p' := by
    have a := back.gold pay k h
    have a' := back.gold pay _ h'
    have pu := a.ages.paper agree
    have pu' := a'.ages.paper agree
    refine (a.well a.powered.sparkle u p).wire
      (a'.well (a'.powered.ferry (fun _ => k.cabin) (fun _ => ρ)) u p') pu pu'.toPaper
      (.inl pu'.full) tendsto_id
      (Eq.refl Q.ledger.heading) (fun i _ => Eq.refl (u i)) ?_
    refine .of_forall fun i => ⟨fun _ => rfl, fun j n A sub pl => ?_⟩
    let w := M.yawCost (mesh n • Colors.fee Q j)
    exact t.courier_post c.amber.valid s (k.x.host i) ρ (r i) (b.rd.jD i) (b.rd'.jD i)
      b.charter (b.sound i) sub pl
      (M.chief.sale k.cabin (k.H i) w (Mitten.Addr (r i).tray A)).sp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Florin
