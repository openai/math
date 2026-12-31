module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Tune
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Pact.Beacon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Moorage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Hut
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Light

/-!
# Year ferry credentials through Earth appointments

Interface from light capsules and a gear with donor
to era pledges. Enable booking even for other donors under
the same gear (needed in comparison).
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
  {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}


open Cuisine Diagonal Cumulus

section
variable {s : Stage g.d.N} {y : s.Packet}
    {I J : Type} {U : UFrame I} {V : UFrame J} {r : U.Branch V}
    {d : Donor W.T.K} {hd : d.p ∉ g.S₀}
    {x : Craft W S s} {v : I → x.View}

abbrev _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Lift.ep (L : Lift y hd x v r) (b : Spark g) :=
  episode b (W.scope d hd) y r L.k L.z L.w
end

structure Pact.Premiere (P : Pact W S (h.next hs)) (b : Spark g) (D : Daylight g.setup)
    (c : Cumulus W S h hs) : Prop where
  floats : P.Floats b c.d
  rings : P.Rings b c.d
  moorage : Moorage b c.d
  book {I J : Type} {U : UFrame I} {V : UFrame J} {r : U.Branch V}
      {x : Craft W S (h.next hs)} {v : I → x.View} {e : Deck U} {m}
      (crew : c.d.Crew x) (loc : Here b (W.G S (h.next hs)) e m)
      {d : Donor W.T.K} {hd : d.p ∉ g.S₀} {off : d.p ∉ S}
      (pay : P.toGear.Pays b W.toPallas D hd)
      {L : Lift (py h hs) hd x v r} :
    letI := c.can
    L.Landed off →
    ∀ (pol : (W.act d hd).Polished) (ι : Bool) (a : ℚ), 0 < a →
      let u := Gig.hut W.toPalace (e := d.eval) (W.scope d hd) pol
      let t := P.toGear.tune b W.toPallas hd ι
      let ep := L.ep b
      ∀ e' n, ep.Open u.rush t e' n →
        L.jump.Air (x.buttons W.shop v) (u.buttons ep.width)
          (sequence g) (xy b ι).face m n 1 →
        ∀ s, ep.Low u t a n s →
          ∀ plug : (L.jump.calendar.harbor (xy b ι).face m n).Plugged,
            Tide.Cross plug (strait b ι P.t a).Wide ((P.issue U x v).recipe m ι a) s

def Festival (W : Hanger g) (D : Daylight g.setup) : Prop :=
  ∀ S h hs (c : Cumulus W S h hs), c.Light →
    ∀ b : Spark g, b.Short →
      ∀ e : Gear g, (∃ (d : Donor W.T.K) (hd : d.p ∉ g.S₀),
          d.p ∉ S ∧ e.Pays b W.toPallas D hd) →
        ∃ P : Pact W S (h.next hs), P.toGear = e ∧ P.Premiere b D c
end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
