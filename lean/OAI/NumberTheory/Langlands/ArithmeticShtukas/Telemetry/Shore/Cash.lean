module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Ephemeris.Wage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Hearth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Move
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Chips
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.WideDues

/-!
# Native payment

Verify horizontal width wage agrees exactly with the native reading
of the deployment bill. Width, visit and route are common by construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

set_option autoImplicit false

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup _root_.Filter _root_.Topology
open Supply Emission Mountain Latitude Cache Probe Clearance

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {I J : Type} {U : UFrame I} {V : UFrame J}
    {α : Preamble W}

namespace Shore

open scoped Flume Shuttles
variable [g.ValidBig] {L : Daylight g.setup} (s : Shore α L U)
variable [HaveLocale] [Flume] [Shuttles]
  [∀ R : Wall.Roster, Wall.WTProgram R] {C : Census} (p : Townhall W.toAgora C)

abbrev scan (d : Bool) :
    RowAward s.hearth.camp (Choreo.Episode.diagonal (Draw.frame U))
      (s.hearth.ep.stop s.hearth.hut).data (α.side d).face s.l.Weight :=
  fun j k => (p.sash s.q.d s.q.good).chips (p.slot s.q.d s.q.good) (α.side d).face
    s.hearth.ep.f (s.hearth.ep.T j) (s.hearth.span j)
    (fun i => k.layouts s.hearth.camp ⟨j,i⟩)

/-- Deployment voucher, at weight. -/
def cash (d : Bool) : Award (α.rCrew I) U s.i.data (α.side d).face s.l.Weight :=
  s.voyage.bill (s.scan p d)

abbrev money (d : Bool) : Award (α.rCrew I) U s.i.data (α.side d).face g.setup.Space :=
  fun k v => s.cash p d k (s.l.read v)


variable [W.toPalace.Installed]

omit [HaveLocale] [Flume] [Shuttles] [∀ R : Wall.Roster, Wall.WTProgram R] in
private lemma camp_worn : eraNative.layouts s.hearth.camp = s.hearth.camp.years.asWorn := by
  have fit := W.fit s.q.d.p s.q.d.eval
  funext j
  exact congrArg₂ (Galley.Layout.mk Costume.seedRoles Costume.testRoles) fit.seed.symm fit.test.symm


private lemma money_spur (d : Bool) (v : g.setup.Space) :
    s.money p d eraNative v =
      Ephemeris.due α p s.q s.w (s.ridge.stop α.b.union) s.c d v := by
  have eq := (W.Q s.q.d s.q.good).film.wideDues_eq (bareDepot _ .direct)
    (α.side d).face α.b.union s.hearth.ep.T s.hearth.span
    ((W.Q s.q.d s.q.good).rMeter (W.rHitch s.q.d s.q.good) U (fun _ => s.c))
    (s.ridge.stop α.b.union)
    (fun j n => (p.sash s.q.d s.q.good).chips (p.slot s.q.d s.q.good) (α.side d).face
      α.b.union (s.hearth.ep.T j) (s.hearth.span j) n (s.l.read v))
    (eraNative.layouts s.hearth.camp) s.camp_worn
  exact eq


theorem money_native (seated : Seated α.b 0 s.w.glow s.i) (d : Bool) (v : g.setup.Space) :
    s.money p d eraNative v = Ephemeris.due α p s.q s.w s.i s.c d v := by
  rw [s.money_spur]
  rw [← seated.pal]

end Shore

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
