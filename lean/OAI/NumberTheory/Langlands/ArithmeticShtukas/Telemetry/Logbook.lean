module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Reservations
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Crew
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo

/-!
# Crew and readings for the year's strengths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission Mountain

namespace Preamble
variable (α : Preamble W)

abbrev rCrew (_ : Preamble W) (I : Type) :=
  Crew.mk (W.Rgov.years I) (W.Rgov.coupon I) (fun _ => W.routes)

abbrev gCrew :=
  Crew.mk (α.G.years MainIdx) (α.G.coupon _) (fun _ => W.routes)

abbrev w := (α.origin 0).w

omit [VelocityKit] [Reamp] in
lemma w_pos (i) : 0 < α.w i := by
  unfold w
  rw [α.speed]
  exact g.clock.speed_pos _ _

end Preamble

namespace Ephemeris
variable {α : Preamble W} (e : Ephemeris α)

abbrev rRoll (d) (x : α.Glow I) (p : α.RPack U) (j) := (e.r d j x p).k

abbrev gRoll (d j) := (e.hall d j).k

namespace Accepted
variable {e} {L : Daylight g.setup} (h : e.Accepted L)
include h

lemma active {N} {x : α.Glow I} {p : α.RPack U}
    (lit : α.Lit N x p) (d j) (pos : 0 < j) :
    Cuisine.Tide.Active (α.strait d j) p.m (e.rRoll d x p j) := by
  obtain ⟨t,ht⟩ := h.rooted.sky lit.good
  exact (h.seeded.r lit ht d j pos).active

lemma activeHall (sun : α.Sunny) (d j) (pos : 0 < j) :
    Cuisine.Tide.Active (α.strait d j) α.hall.data (e.gRoll d j) := by
  obtain ⟨_,_,_,ok⟩ := sun
  obtain ⟨t,ht⟩ := h.rooted.sky (ok.bright 0).good
  exact (h.seeded.hall ok ht d j pos).active

end Accepted
end Ephemeris

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
