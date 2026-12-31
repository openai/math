module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Launch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Promenade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Inlet

import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY.Spire
import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Swift
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Lane.ClearLane
import OAI.NumberTheory.Langlands.PassDown

import OAI.NumberTheory.Langlands.LatticeModifications.Place.Lattice
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Launching by the two oracles

For `arcLaunch`, combine the horizontal oracle (given here by
Promenade and Inlet) with annual disk clearance (Amber, a premise
at each use of ArcLaunch).
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

open ArcRY Supply

namespace Hanger

open ArithmeticIntersections

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    (W : Hanger g) [W.Reception]

section

variable {S : Finset Nat.Primes} [(W.T.levelLock S).CanFold]
    {d : Donor W.T.K} (hd : d.p ∉ g.S₀) (hs : d.p ∉ S)
    {s : Stage g.d.N} {y : s.Packet}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    (X : Spark g) (r : Passage d.p y U V)

variable (y) in
private abbrev arcExhibit : Exhibit (W.gsys S s) (W.act d hd) s.Packet :=
  fun k z _ x => (W.mic d hd S hs).r.demo y k x z

private abbrev arcPurse (S : Finset Nat.Primes) (s : Stage g.d.N) (I : Type) :=
  (W.grove S s (W.τ s)).purse (X.ramp I)

omit [VelocityKit] [Reamp] in
private lemma presents :
    r.Presents (W.scope d hd) X (W.arcExhibit hd hs y) (W.arcHatch hd hs X r) := by
  intro C j Z x
  rfl

open Tender

omit [Reamp] [W.Reception] in
variable (y) in
private lemma lights (inlet : W.Inlet) (prom : W.Promenade) (hS : g.S₀ ⊆ S) (hx : X.Short) :
    Illuminates (W.scope d hd) X (W.arcExhibit hd hs y) y (W.arcPurse X S s I) := by
  intro J U V b k z sound A e rate x paid
  have lane := inlet.coast hd hs sound (hx.straight U s hs) (X := fun _ => X.colors)
    (.of_forall fun _ => rfl)
  have here := (prom.gpass hS (W.τ s) lane rate (b := x)).mp paid
  have pays : Pays (S := g.setup) (B := W.bg) (X := fun _ => W.gsys S s) (Y := fun _ => (W.o d hd).sys)
      (a := lot A e) ((W.mic d hd S hs).r.tides b y k z) b x
      (fun j => W.arcExhibit hd hs y (k j) (z j) (x (b.base j))) :=
    ⟨fun i j => W.arcExhibit hd hs y (k j) (z j) (x i),
      .of_forall fun i => (W.mic d hd S hs).r.tide_rel (b.over i) y k z (x i),
      .of_forall fun _ => rfl⟩
  have live := lane.works.live lane.climate rate.toOn
  have late := (pays.pass_iff (o := W.o d hd) (y := fun _ => g.slot (W.scope d hd))
    (T := fun _ j => g.coast (W.scope d hd) y (k j) (z j) X.colors)
    live).mp here
  exact late

end

/-- Activation of old unary preparations across a weaving passage. -/
public theorem arcLaunch (inlet : W.Inlet) (prom : W.Promenade) :
    W.ArcLaunch where
  active := by
    intro S _ hS d hd hs s y I J U V X r amber hx hr a ha
    have hc : a.card.tempo.Valid := ha.time _ (Finset.mem_singleton_self _)
    have shape : a.card.shape = X.face := Finset.Subset.antisymm ha.pal.2 ha.pal.1
    have und : (singletonDeck a.card).Under X.face := {
      valid := Deck.valid_singleton _ hc
      nonempty := Finset.singleton_nonempty _
      shape _ h := by rw [Finset.mem_singleton.mp h, shape]; exact X.nonempty
      sub _ h := by rw [Finset.mem_singleton.mp h, shape]
    }
    have ok : ((W.G S s).gPatch (X.ramp I)).OK {a.card} a.data := ha.works
    have hrge : ∀ b ∈ X.face, g.d.Range g.clock (Real.log d.p) (X.colors b) :=
      fun b _ => (hx.short b).range.mono (Lists.half_le_log d.p.property.one_lt)
    have h := presents W hd hs X r
    exact Passage.active_of Place.strong hr hrge hc shape (Tender.fast und) rfl
      (fun _ _ => rfl) ok
      (h.sends hrge amber (W.lights hd hs y X inlet prom hS hx)) h.recolors

end Hanger
end OAI.NumberTheory.Langlands.ArithmeticShtukas
