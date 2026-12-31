module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Pass
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Canvas
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Light
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Light.Crossing

/-!
# Crossings on long and thin voyages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Emission
open Filter WireSys
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable [VelocityKit.{0}] [Reamp.{0}]

variable {W : Hanger g} {S : Finset Nat.Primes}
variable {h : Stage g.d.N} {hs : h.size < g.d.N}
variable (c : Cumulus W S h hs)

open Ketch
variable {I J M : Type} {Y : UFrame I} {V : UFrame J} {R : UFrame M}

variable {c}
namespace Light
variable (l : c.Light)
include l

lemma ferry_pass {x y : Ship W.store (W.gsys S (h.next hs)).op}
    {v : I → x.View} {w : J → y.View} {b : Y.Branch V} {f : Ferry x v y w b}
    (hx : c.d.Crew x) (hy : c.d.Crew y) (hf : f.OK) :
    Ketch.Cruise.Pass (G := c.big) (f.cruise.schooner W.shop) :=
  fun _ hp => ⟨(l.sail hx hy hf).fair.sails, _, l.crossing hx hy hf hp le_rfl, rfl⟩

lemma rise_ok [RankQuotients.{0}] {v : Voyage Y V} {m} (long : v.Long m) :
    (c.d.ferryRise v.b v.d).OK :=
  Harbor.okRise l.register.ready (Eventually.of_forall long.large)

lemma pass_south [RankQuotients.{0}] {v : Voyage Y V} {m} (long : v.Long m) :
    (c.southerly v).Pass :=
  l.ferry_pass .south .vert (l.rise_ok long)

variable {w : Winter Y V R}

open scoped _root_.Topology

lemma dive_ok (thin : w.Thin) :
    (c.d.ferryDive R w.b w.voyage.d w.σ).OK := by
  apply Harbor.okDive l.register.ready
  refine Eventually.of_forall fun i => ⟨?_, thin.month i⟩
  exact tendsto_nhdsWithin_iff.mpr
    ⟨thin.small i, Eventually.of_forall fun j => (w.voyage.d j).2⟩

lemma pick_ok (thin : w.Thin) :
    (c.d.ferryPick R (w.voyage.morning c.U) w.move).OK :=
  Harbor.okPick l.register.ready (Eventually.of_forall fun i => thin.move i c.U)

lemma pass_east (thin : w.Thin) : (c.easterly w).Pass :=
  l.ferry_pass (.polar R) .vert (l.dive_ok thin)

lemma pass_west (thin : w.Thin) :
    Ketch.Cruise.Pass (G := c.big) (c.westerly w) :=
  l.ferry_pass (.polar R) .north (l.pick_ok thin)

lemma east_channel [BareLaw] [CableKit] [Theme.GrowLaw]
    (thin : w.Thin) {p : Spark g} (hp : p.Short) {A}
    (ha : p.face ⊆ A) :
    Bonus.Channel (v := c.v) (d := w.voyage.d) (bareDepot W.bg.N.op .direct)
      (c.easterly w).shift p A :=
  (l.crossing (.polar R) .vert (l.dive_ok thin) hp ha).channel
    (bareLaw W.bg.N.op .direct).toBasicLaw

end Light

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
