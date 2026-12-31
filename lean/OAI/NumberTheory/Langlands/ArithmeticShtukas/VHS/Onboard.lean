module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Lift
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Pact
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Gear.Pays.Air

/-!
# Era to actual booking — eligibility
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]

  {W : Hanger g} {S : Finset Nat.Primes} {s : Stage g.d.N}
  {I J : Type} {U : UFrame I} {V : UFrame J} {r : U.Branch V}
  {x : Craft W S s} {v : I → x.View}
  {d : Donor W.T.K} {hd : d.p ∉ g.S₀} {y : s.Packet}
  {L : Lift y hd x v r}
  [(W.T.levelLock S).CanFold] {hs : d.p ∉ S}


open Filter

lemma projects (h : L.Guided hs) : Projects y r L.k L.z L.w :=
  ⟨h.sound, h.far⟩

lemma enclosed [TicketKit] (h : L.Guided hs) (m n) :
    ∀ᶠ i in U.f, ∀ ok, ((L.jump.calendar.scope m n).foot i ok).lens.Closed := by
  filter_upwards [h.aligns] with i he
  obtain ⟨t, _, o, _, e⟩ := he.2
  change ∀ ok, ((L.jump.coil i).day.foot (m i) n ok).lens.Closed
  rw [e]
  exact fun ok => (o.printed.ticket _ _ ok).closed

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
