module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Canvas
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Chandler.Vanes

/-!
# The thin rudder

Use polar pickup as the month-angle picking device. It serves also
to track the thin journey west: pick follows the exact row all the
way through the turn.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter
open Ketch
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {I J : Type} {Y : UFrame I} {V : UFrame J}
variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N}
variable {hs : h.size < g.d.N} (c : Cumulus W S h hs)

variable {M : Type}

abbrev rudder (R : UFrame M) :
    Chandler.Skiff (A := c.Ang) (M := M) hs (c.pole R) where
  sea := c.d.month R
  inc := c.d.t.inc
  res := c.d.t.res
  pick := c.d.pickup R

variable {R : UFrame M} {c}

lemma Capsule.fuel (a : c.Capsule) :
    (c.rudder R).Fueled c.radio (c.pole R).tin W.seed where
  valid := Harbor.pickup_valid a.register.ready
  seed := by
    intro X x hx
    obtain ⟨q, hq, ok⟩ :=
      Harbor.pickup_supported (A := R) (x := x) a.register.ready a.register.lots.here hx
    refine ⟨q, hq, fun i => ?_⟩
    intro s t e
    change (c.d.G.ctrl.run _).wireSb (c.d.t.inc.sb _) =
      (c.d.G.ctrl.run _).wireSb (c.d.t.inc.sb _)
    rw [← a.register.ready.tie.move_inc, ← a.register.ready.tie.move_inc]
    exact congrArg c.d.t.inc.sb (ok i e)
  sticker := by
    intro X x
    have e := c.d.pickup_special R ((W.gsys S (h.next hs)).toOp _ x)
    rw [c.d.turn] at e
    exact e

variable (w : Winter Y V R)

lemma Capsule.westerly (a : c.Capsule) :
    (c.westerly w).helix.Delivers (L := c.d.H.sys) (fun _ => (c.rudder R).pick) w.move
      (fun _ _ x => x) := by
  refine Eventually.of_forall fun i _ x => ?_
  obtain ⟨q, hq⟩ := (a.fuel (R := R)).valid.lifts x
  exact ⟨q, hq, Harbor.servo_pick W.shop a.register.ready (w.voyage.morning c.U) i w.move hq⟩

lemma Capsule.heel (a : c.Capsule) :
    (c.heel w).Delivers (L := c.d.H.sys) (fun _ => (c.rudder R).pick) w.move
      (fun _ _ x => x) := by
  exact (a.westerly w).trans (c.turn _) (fun _ _ x => x)
    (Eventually.of_forall fun j => ⟨Bend.west_valid c.k _ j, fun _ => rfl⟩)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
