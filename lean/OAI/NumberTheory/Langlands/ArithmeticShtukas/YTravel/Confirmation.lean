module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Trip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Drive.DriverPay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Booked.Confirm
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare

/-!
Viability of both appointments, and existence of salary at the small one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel

open LatticeModifications Windrose Aero Supply Emission
open ArithmeticIntersections Arith Couture

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] {W : Hanger g}
  [VelocityKit.{0}] [Reamp.{0}]

abbrev depot (W : Hanger g) := bareDepot W.bg.N.op .direct

/-- Fragment of Sunny. -/
structure Forecast (W : Hanger g) : Prop where
  drive : W.Rgov.Drive (depot W) (W.bg.fuel g.setup)
  theta (d hd) : (W.scope d hd).theta = g.frob d.F
  promo (d hd) : ∃ a, (W.Q d hd).RPromo d (W.rHitch d hd) a

lemma Forecast.confirm (s : Forecast W)
    {d : Donor W.T.K} {hd sd} {p : AbsPlan g W.T.K} {B : Face} {X : Col → g.clock.Color}
    (mem : Visit.high d 0 ∈ p.visits)
    (ok : p.OK) (ne : B.Nonempty) (fits : ∀ a ∈ B, p.Fits (X a)) :
    (W.levelVisit d hd sd p B X).Viable :=
  (Hanger.Booked.level W d hd p B X (s.theta ..) mem ok ne fits).viable sd
    (s.theta ..) s.drive.toRUp (s.promo ..)

namespace Trip

variable (r : Trip W)

abbrev Salaried := W.Rgov.Salaried r.cut r.n (r.small.palette mainU)

lemma exists_salaried [Theme.GrowLaw] [StandardLaw] (s : Forecast W) :
    ∃ i, r.Salaried i :=
  s.drive.salary_exists r.spring.zero.ok r.spring.pal

variable [g.ValidBig]

lemma start_viable (s : Forecast W) : r.start.Viable :=
  s.confirm (List.mem_cons_of_mem _ List.mem_cons_self) r.spring.zero.ok r.small_ne r.spring.fits

lemma finish_viable (s : Forecast W) : r.finish.Viable :=
  s.confirm List.mem_cons_self r.ok.plain r.lot_ne (fun i h => (porch_fits (r.colors i h)).plain)

end Trip
end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
