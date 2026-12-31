module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Lamp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY.Passage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Reception

/-!
# The Era comparison license

After a raw angle trajectory, rush brings us to the terminal
stage. Our Era comparison hypothesis is that, to ensure equality
of the paired payouts, it suffices to check Milk supply at the full
stage, and in that check we may assume the two paths have valid
twists.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter

lemma tendsto_tail {I J : Type} {U : UFrame I} {V : UFrame J} (b : U.Branch V) (i : I) :
    Tendsto Sigma.fst ((Service.tail b).over i).f (b.over i).f :=
  ((UFrame.Branch.left V (fun _ => Rush.frame)).intoAfter (b.over i)).tendsto

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (W : Hanger g) (S : Finset Nat.Primes) (s : Stage g.d.N)

namespace Chandler

open ArcRY Rush

variable {W S s} [W.Reception] [(W.T.levelLock S).CanFold]
variable (c : Chandler W) (h : c.d.p ∉ S) (z : Skipper W S s)
variable {y : s.Packet} (r : Passage c.d.p y U V)

abbrev t := W.t c.d c.away

/-- Terrain at the specified side of the island. -/
abbrev fee (p : Spark g) (e : Bool) (j) :=
  (r.isle g c.Q.scope p.colors j).T e

/-- Cut travel at these years to the common endpoint shore. -/
abbrev Route := Helix (z.deck U) (Service.tail r.leg) (shore c.haven.plate V r.W)

abbrev hatch (j) := W.hatch c.d c.away S h y (r.k j) (r.band j).a

abbrev cup (j : J) : Cup c.t (W.gsys S s) where
  a := (r.band j).a
  z e := ⟨r.z e j, (r.band j).fits e⟩
  w := Cloud.normalize (r.W j)
  h := (r.w j).h + (r.w j).step + (r.w j).step
  hatch := c.hatch h r j

abbrev mark (e : Bool) (j) := (c.cup h r j).mark e

abbrev cups (j : StageIdx J) := c.cup h r j.1

abbrev streams (k : Bool → c.Route z r) (i : I) : Streams (c.cups h r) z.O :=
  fun e => (k e).twist i

/-- For this pair of routes, milk can be had after each old year (ae).
We build in the permission here to request validity of both junctions of
the routes for that year. -/
def Full (k : Bool → c.Route z r) : Prop :=
  ∀ᶠ i in U.f,
    (∀ e, ((k e).twist i).Valid ((Service.tail r.leg).over i)) →
    ∃ m : Milk (c.cups h r) z.O, m.Supply (W.rxValid c.d c.away)
      ((Service.tail r.leg).over i) z.tin (c.streams h z r k i)

/-- Both routes give the same realized payouts. -/
abbrev Equal (p : Spark g) (i : (W.G S s).Pad U) (k : Bool → c.Route z r) : Prop :=
  TwinPay c.haven.plate (k false) (k true) c.fare p.face (c.fee r p false) (c.fee r p true) i

/-- Era comparison license: valid arc with active short spark;
year milk supply implies equal payouts for the pair. -/
def Quota : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {y : s.Packet} {r : Passage c.d.p y U V}
    {p : Spark g} {i} {k},
    p.Short → (hull W S s).Active p i → r.Valid → c.Full h z r k → c.Equal z r p i k

end Chandler

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
