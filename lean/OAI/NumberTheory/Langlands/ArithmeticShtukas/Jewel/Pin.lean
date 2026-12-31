module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Diadem
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Isle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Squall
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.VoyagePlan
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Pact
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Routing

/-! # Era shells from a pinned diadem and a pact -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac
open _root_.CategoryTheory Filter ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest VHS

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {S : Finset Nat.Primes}
  {h : Stage g.d.N} {hs : h.size < g.d.N}
  {c : Cumulus W S h hs}
  {I J : Type} {U : UFrame I} {V : UFrame J}


def Pin (_ : Cumulus W S h hs) :=
  Diadem g × Pact W S (h.next hs)

namespace Pin

abbrev nativeKit : Mountain.Kit :=
  ⟨Costume.seedRoles, Costume.testRoles, .mk seedLane, .mk testLane⟩

abbrev wear (k : Knapsack) : Knapsack := {k with Y := nativeKit}

abbrev Gov (_ : Cumulus W S h hs) := W.G S (h.next hs)

abbrev isle (c : Cumulus W S h hs) : Isle c.d.s :=
  ⟨(Gov c).script, c.d.seed, c.d.vessel W.shop⟩

variable (p : Pin c)

abbrev pact : Pact W S (h.next hs) := p.2

abbrev stone : Diadem g := {p.1 with t := p.pact.t, k := wear p.1.k}

abbrev yard := (isle c).yard p.stone.game

abbrev costume (U : UFrame I) (x : Craft W S (h.next hs)) (z : Routing x W.routes) (w : I → x.View) :
    Dress (Gov c) U where
  x := ⟨x.years W.shop w, x.buttons W.shop w, fun _ => z.route⟩
  poll := p.pact.issue U x w

abbrev north (U : UFrame I) :=
  p.costume U c.d.north (c.d.northRoute _) (fun _ => ())

abbrev vert (U : UFrame I) (w : I → SpanWidth) :=
  p.costume U c.d.vert (c.d.vertRoute _) w

abbrev shell (U : UFrame I) (w : I → SpanWidth) (m) :=
  p.stone.shell (p.vert U w) m

abbrev cab (L : Lock p.yard) (m : L.Officers) :
    Shell p.stone.game L.years L.U m :=
  p.shell L.U L.w m

abbrev quay (i : Node (Gov c) U) : Quay p.yard :=
  ⟨_, U, i.data⟩

abbrev test (i : Node (Gov c) U) : (p.quay i).Test :=
  fun w => (p.cab ((p.quay i).lock w) i.data).Accept

end Pin
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
